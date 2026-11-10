#!/bin/bash
# The test build: poisoned (src/export.hpp) and with the sanitizers on.
#
#   * A dropped node stays in the table, dead; reading it stops the program.
#     So does a stale index into the tables, which the normal build would
#     read as some other term.
#   * instantiate_rev and abstract are checked against their definitions
#     (src/expr.cpp).
#   * The hand-written tables (IdxMap, Interner, compact's Relocation) are
#     checked, answer by answer, against a std::unordered_map that holds the
#     same entries.
#   * Regions collect every few hundred nodes, so small tests collect too.
#
# Then the arena tests run twice, the second time with every cache off
# (CXXLEAN_NO_CACHE=1): the verdicts must not change. A test that fails a
# check shows up as "error". Slow tests take longer here, and those that
# make many terms decline sooner, as the dead nodes count against the
# limit of one declaration.
#
# Usage: tools/poison_test.sh [ARENA_TESTS_DIR]   (default arena-tests)
set -euo pipefail
cd "$(dirname "$0")/.."
TESTS=${1:-arena-tests}
cmake -S . -B build-poison -G Ninja -DCMAKE_BUILD_TYPE=RelWithDebInfo \
  -DCXXLEAN_POISON=ON -DCXXLEAN_SANITIZE=ON >/dev/null
ninja -C build-poison
ctest --test-dir build-poison --output-on-failure
# Exit codes of their own, so that no check failure looks like a verdict.
export ASAN_OPTIONS=exitcode=99:detect_leaks=0
export UBSAN_OPTIONS=halt_on_error=1:exitcode=98:print_stacktrace=1
tools/run_tests.py "$TESTS" --bin build-poison/cxxlean --timeout 300
CXXLEAN_NO_CACHE=1 tools/run_tests.py "$TESTS" --bin build-poison/cxxlean --timeout 300
