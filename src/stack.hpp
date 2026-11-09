// Running the checker on a thread with a large stack.
//
// The checker recurses on the structure of terms: infer, whnf, def eq and
// instantiate each call themselves on the parts of a term. A term nested
// thousands deep (arena's app-lam: 4000 lambdas, one inside the next)
// then needs a stack deeper than the 8 MB a process gets by default, and
// running out of stack kills the process. The official Lean also runs on
// threads with large stacks.
//
// A thread's stack is address space set aside, not memory: only the pages
// a deep recursion actually reaches are ever backed by memory.
#pragma once

#include <malloc.h>
#include <pthread.h>

#include <cstddef>
#include <exception>
#include <stdexcept>

namespace cxxlean {

inline constexpr size_t kStackBytes = size_t{1} << 30;  // 1 GiB

// Runs f() on a new thread with a stack of `bytes`, waits for it, and
// passes on what it throws.
//
// The new thread allocates from the same malloc arena as the one that
// read the file: glibc would give it an arena of its own, where the
// memory the reader gave back is not found again (14 MB more on Init).
template <class F>
void run_with_stack(size_t bytes, F f) {
  mallopt(M_ARENA_MAX, 1);
  struct Job {
    F* f;
    std::exception_ptr error;
  } job{&f, nullptr};
  auto body = [](void* p) -> void* {
    Job* j = static_cast<Job*>(p);
    try {
      (*j->f)();
    } catch (...) {
      j->error = std::current_exception();
    }
    return nullptr;
  };
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, bytes);
  pthread_t thread;
  const int err = pthread_create(&thread, &attr, body, &job);
  pthread_attr_destroy(&attr);
  if (err != 0) throw std::runtime_error("cannot start the checking thread");
  pthread_join(thread, nullptr);
  if (job.error) std::rethrow_exception(job.error);
}

}  // namespace cxxlean
