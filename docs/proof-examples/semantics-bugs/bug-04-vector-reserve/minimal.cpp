#include <cstdint>
#include <stdexcept>
#include <vector>

std::vector<int64_t> lhl_test() {
  std::vector<int64_t> out;
  std::vector<int64_t> v{1, 2, 3};
  uint64_t huge = (std::vector<int64_t>::size_type)(int64_t)-3;
  try {
    v.reserve(huge);
    out.push_back((int64_t)v.size() + 100);
  } catch (const std::exception&) {
    out.push_back(-14001);
  }
  return out;
}
