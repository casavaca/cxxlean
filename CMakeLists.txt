cmake_minimum_required(VERSION 3.20)
project(cxxlean CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_EXPORT_COMPILE_COMMANDS ON)

if(NOT CMAKE_BUILD_TYPE)
  set(CMAKE_BUILD_TYPE Release)
endif()

add_compile_options(-Wall -Wextra -Wpedantic)

add_executable(cxxlean
  src/main.cpp
  src/json.cpp
  src/export.cpp
  src/expr.cpp
)

add_executable(expr_test tests/expr_test.cpp src/expr.cpp)
enable_testing()
add_test(NAME expr_test COMMAND expr_test)
