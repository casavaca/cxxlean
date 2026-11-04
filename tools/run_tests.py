#!/usr/bin/env python3
"""Run cxxlean on the Lean Kernel Arena test files and tally the results.

The tests come from https://arena.lean-lang.org/lean-arena-tests.tar.gz, which
unpacks into good/ (should be accepted) and bad/ (should be rejected);
good/corner-cases/ allows either answer.

Usage: run_tests.py TESTS_DIR [--bin build/cxxlean] [--timeout 60] [-l]
"""
import argparse
import collections
import pathlib
import subprocess
import sys

WORDS = {0: "accept", 1: "reject", 2: "decline"}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("tests", type=pathlib.Path)
    ap.add_argument("--bin", default="build/cxxlean")
    ap.add_argument("--timeout", type=float, default=60)
    ap.add_argument("-l", "--list", action="store_true", help="print every test result")
    args = ap.parse_args()

    tally = collections.defaultdict(collections.Counter)
    for path in sorted(args.tests.rglob("*.ndjson")):
        rel = path.relative_to(args.tests)
        expect = rel.parts[0]  # good or bad
        group = rel.parts[1] if len(rel.parts) > 2 else "libs"
        if group == "corner-cases":
            expect = "either"
        try:
            p = subprocess.run([args.bin, str(path)], capture_output=True, text=True, timeout=args.timeout)
            got = WORDS.get(p.returncode, "error")
            msg = p.stderr.strip().splitlines()[-1] if p.stderr.strip() else ""
        except subprocess.TimeoutExpired:
            got, msg = "timeout", ""
        if got in ("decline", "error", "timeout"):
            verdict = got
        elif expect == "either" or (expect, got) in (("good", "accept"), ("bad", "reject")):
            verdict = "correct"
        else:
            verdict = "WRONG"
        tally[f"{expect}/{group}"][verdict] += 1
        if args.list or verdict == "WRONG":
            print(f"{verdict:8} {rel}  {msg}")

    cols = ["correct", "WRONG", "decline", "error", "timeout"]
    print(f"\n{'group':28}" + "".join(f"{c:>9}" for c in cols))
    total = collections.Counter()
    for g in sorted(tally):
        total.update(tally[g])
        print(f"{g:28}" + "".join(f"{tally[g][c]:9}" for c in cols))
    print(f"{'total':28}" + "".join(f"{total[c]:9}" for c in cols))
    return 1 if total["WRONG"] else 0


if __name__ == "__main__":
    sys.exit(main())
