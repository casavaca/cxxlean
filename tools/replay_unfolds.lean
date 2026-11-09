/-
The official kernel's unfold counts for one declaration of an export file
(an arena test, say), to compare with cxxlean's
(`SMOKE_ONLY=name build/infer_smoke FILE`). Like kernel_unfolds.lean, but for
files whose Lean source we do not have: it reads the export back with
lean4export's parser and replays its declarations, in order, into an empty
kernel environment, with the unfold counter on for the one named.

Usage, with the Lean version the file was exported with and a lean4export
built for it (tools/nat_fingerprints.sh says how):

  LEAN_PATH=data/lean4export-4.34/.lake/build/lib/lean:$TOOLCHAIN/lib/lean \
    $TOOLCHAIN/bin/lean --run tools/replay_unfolds.lean FILE NAME
-/
import Export.Parse
import Lean
open Lean

-- The declaration that adds `n`, or none when another one does (the
-- constructors and recursors come with their inductive type, the Quot
-- constants all at once).
def toDecl (ex : Export.ExportedEnv) (n : Name) : Option Declaration :=
  match ex.constMap[n]? with
  | some (.axiomInfo v) => some (.axiomDecl v)
  | some (.defnInfo v) => some (.defnDecl v)
  | some (.thmInfo v) => some (.thmDecl v)
  | some (.opaqueInfo v) => some (.opaqueDecl v)
  | some (.quotInfo v) => match v.kind with | .type => some .quotDecl | _ => none
  | some (.inductInfo v) =>
    if v.all.head? != some n then none else
    let types := v.all.map fun t =>
      match ex.constMap[t]? with
      | some (.inductInfo tv) =>
        { name := t, type := tv.type,
          ctors := tv.ctors.map fun c => { name := c, type := (ex.constMap[c]!).type } : InductiveType }
      | _ => { name := t, type := default, ctors := [] }
    some (.inductDecl v.levelParams v.numParams types v.isUnsafe)
  | _ => none

def main (args : List String) : IO Unit := do
  let [file, target] := args | throw (.userError "usage: replay_unfolds FILE NAME")
  let h ← IO.FS.Handle.mk file .read
  let ex ← Export.parseStream (IO.FS.Stream.ofHandle h)
  let mut env := (← mkEmptyEnvironment).toKernelEnv
  for n in ex.constOrder do
    let some d := toDecl ex n | continue
    let isTarget := d.getNames.any (·.toString == target)
    let start ← IO.monoMsNow
    match (env.enableDiag isTarget).addDeclCore 0 1024 d none with
    | .error _ => IO.println s!"kernel error at {n}"; return
    | .ok env' =>
      if isTarget then
        let counts := env'.diagnostics.unfoldCounter.toList.toArray.qsort (fun a b => a.2 > b.2)
        let total := counts.foldl (fun s p => s + p.2) 0
        IO.println s!"{target}: {total} unfolds, {(← IO.monoMsNow) - start} ms"
        for (c, k) in counts[0:40].toArray do IO.println s!"{k}  {c}"
        return
      env := env'.enableDiag false
  IO.println s!"{target} not found"
