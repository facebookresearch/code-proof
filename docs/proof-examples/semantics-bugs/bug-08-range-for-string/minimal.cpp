#include <cstdint>
#include <string>
#include <vector>

std::vector<int64_t> lhl_test() {
  std::vector<int64_t> out;
  std::string s = "ab";
  for (char z : s) {
    out.push_back(z);
  }
  return out;
}
