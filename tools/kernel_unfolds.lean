/-
The official kernel's unfold counts for one declaration, to compare with
cxxlean's (`SMOKE_ONLY=name build/infer_smoke data/init.ndjson`). Both count
the same events: each delta unfolding of a constant, and each recursor or
Quot reduction, by name.

Usage: set the name below, then, with the toolchain of the export,

  lean tools/kernel_unfolds.lean

It re-adds the declaration under a new name with the kernel's diagnostics on,
and prints the total and the forty most unfolded constants.
-/
import Lean
open Lean Elab Command

def kernelUnfolds (s : String) : CommandElabM Unit := liftCoreM do
  let env ← getEnv
  let some (_, ci) := env.constants.toList.find? (fun (n, _) => n.toString == s)
    | throwError "not found: {s}"
  let decl ← match ci with
    | .thmInfo t => pure (Declaration.thmDecl { t with name := `copy })
    | .defnInfo d => pure (Declaration.defnDecl { d with name := `copy })
    | _ => throwError "not a theorem or definition"
  match (env.toKernelEnv.enableDiag true).addDeclCore 0 1024 decl none with
  | .error _ => throwError "kernel error"
  | .ok kenv =>
    let counts := kenv.diagnostics.unfoldCounter.toList.toArray.qsort (fun a b => a.2 > b.2)
    let total := counts.foldl (fun n p => n + p.2) 0
    logInfo m!"{total} unfolds\n{counts[0:40].toArray.toList}"

run_cmd kernelUnfolds "_private.Init.Data.Char.Ordinal.0.Char.succ?._proof_5"
