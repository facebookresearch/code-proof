// Range-for over std::string and std::string_view visits each
// byte as a char (i8, -fsigned-char); bytes >= 0x80 therefore
// visit as negative values.
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

int64_t probe(std::string_view v) {
  int64_t r = 0;
  for (char z : v) {
    r += z;
  }
  return r;
}

std::vector<int64_t> lhl_test() {
  std::vector<int64_t> out;
  std::string s = "ab";
  for (char z : s) {
    out.push_back(z);
  }
  std::string neg = "\xff\x01";
  for (char z : neg) {
    out.push_back(z);
  }
  out.push_back(probe("abc"));
  const std::string cs = "xy";
  int64_t t = 0;
  for (char z : cs) {
    t += z;
  }
  out.push_back(t);
  return out;
}
