// Below `max_size()`, `std::vector<T>::reserve(n)` is a no-op,
// capacity not being observable; past it, the call throws
// `std::length_error` ([vector.capacity]). Past every element
// type's `max_size()` lies the huge count `(size_type)-3`, while
// the small counts stay no-ops, passed through a `uint64_t`
// variable as the callers pass them.
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

std::vector<int64_t> lhl_test() {
  std::vector<int64_t> out;
  std::vector<int64_t> v{1, 2, 3};
  uint64_t small = 100;
  // Never failing to allocate it on the reference run, yet large
  // enough to count as a true reserve: 2^20 elements (8 MiB).
  uint64_t medium = (uint64_t)1 << 20;
  uint64_t huge = (std::vector<int64_t>::size_type)(int64_t)-3;
  try {
    v.reserve(small);
    out.push_back((int64_t)v.size());
  } catch (const std::exception&) {
    out.push_back(-14011);
  }
  try {
    v.reserve(medium);
    out.push_back((int64_t)v.size());
  } catch (const std::exception&) {
    out.push_back(-14012);
  }
  try {
    v.reserve(huge);
    out.push_back((int64_t)v.size() + 100);
  } catch (const std::exception&) {
    out.push_back(-14001);
  }
  std::vector<std::string> s;
  try {
    s.reserve((std::vector<std::string>::size_type)(int64_t)-3);
    out.push_back((int64_t)s.size() + 100);
  } catch (const std::exception&) {
    out.push_back(-14002);
  }
  return out;
}
