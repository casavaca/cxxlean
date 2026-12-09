cmake_minimum_required(VERSION 3.20)
project(cxxlean CXX)

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()

add_compile_options(-Wall -Wextra -Wpedantic)

# Test builds. CXXLEAN_POISON: dropped nodes stay in the tables, dead, and
# reading one stops the program (src/export.hpp). CXXLEAN_SANITIZE: the
# compiler's checks for reads out of bounds, of freed memory, and undefined
# behaviour. tools/poison_test.sh builds both together in build-poison.
option(CXXLEAN_POISON "Keep dropped nodes dead and stop on reading one" OFF)
option(CXXLEAN_SANITIZE "AddressSanitizer and UndefinedBehaviorSanitizer" OFF)
if(CXXLEAN_POISON)
  add_compile_definitions(CXXLEAN_POISON)
endif()
if(CXXLEAN_SANITIZE)
  add_compile_options(-fsanitize=address,undefined -fno-omit-frame-pointer -fno-sanitize-recover=undefined)
  add_link_options(-fsanitize=address,undefined)
endif()

add_library(cxxlean_core STATIC
  src/json.cpp
  src/export.cpp
  src/level.cpp
  src/expr.cpp
  src/typecheck.cpp
  src/whnf.cpp
  src/collect.cpp
  src/defeq.cpp
  src/decl.cpp
  src/inductive.cpp
  src/quot.cpp
  src/literal.cpp
  src/sha256.cpp
  src/fingerprint.cpp
)
find_library(GMP_LIB gmp REQUIRED)
find_library(GMPXX_LIB gmpxx REQUIRED)
find_package(Threads REQUIRED)
target_link_libraries(cxxlean_core ${GMPXX_LIB} ${GMP_LIB} Threads::Threads)

add_executable(cxxlean src/main.cpp)
target_link_libraries(cxxlean cxxlean_core)

add_executable(nat_fingerprints tools/nat_fingerprints.cpp)
target_link_libraries(nat_fingerprints cxxlean_core)

add_executable(infer_smoke tools/infer_smoke.cpp)
target_link_libraries(infer_smoke cxxlean_core)

add_executable(expr_test tests/expr_test.cpp)
target_link_libraries(expr_test cxxlean_core)
add_executable(typecheck_test tests/typecheck_test.cpp)
target_link_libraries(typecheck_test cxxlean_core)
add_executable(level_test tests/level_test.cpp)
target_link_libraries(level_test cxxlean_core)
add_executable(inductive_test tests/inductive_test.cpp)
target_link_libraries(inductive_test cxxlean_core)
add_executable(recursor_test tests/recursor_test.cpp)
target_link_libraries(recursor_test cxxlean_core)
add_executable(quot_test tests/quot_test.cpp)
target_link_libraries(quot_test cxxlean_core)
add_executable(literal_test tests/literal_test.cpp)
target_link_libraries(literal_test cxxlean_core)
add_executable(nested_test tests/nested_test.cpp)
target_link_libraries(nested_test cxxlean_core)
add_executable(eager_test tests/eager_test.cpp)
target_link_libraries(eager_test cxxlean_core)
add_executable(eta_test tests/eta_test.cpp)
target_link_libraries(eta_test cxxlean_core)
add_executable(unit_like_test tests/unit_like_test.cpp)
target_link_libraries(unit_like_test cxxlean_core)
enable_testing()
add_test(NAME expr_test COMMAND expr_test)
add_test(NAME typecheck_test COMMAND typecheck_test)
add_test(NAME level_test COMMAND level_test)
add_test(NAME inductive_test COMMAND inductive_test)
add_test(NAME recursor_test COMMAND recursor_test ${CMAKE_SOURCE_DIR}/tests/lean/recursors.ndjson)
add_test(NAME quot_test COMMAND quot_test ${CMAKE_SOURCE_DIR}/tests/lean/quot.ndjson)
add_test(NAME literal_test COMMAND literal_test ${CMAKE_SOURCE_DIR}/tests/lean/literals.ndjson)
add_test(NAME nested_test COMMAND nested_test ${CMAKE_SOURCE_DIR}/tests/lean/nested.ndjson)
add_test(NAME eager_test COMMAND eager_test ${CMAKE_SOURCE_DIR}/tests/lean/eager.ndjson)
add_test(NAME eta_test COMMAND eta_test ${CMAKE_SOURCE_DIR}/tests/lean/eta_major.ndjson)
set_tests_properties(eta_test PROPERTIES TIMEOUT 30)
add_test(NAME unit_like_test COMMAND unit_like_test ${CMAKE_SOURCE_DIR}/tests/lean)
set_tests_properties(unit_like_test PROPERTIES TIMEOUT 30)
