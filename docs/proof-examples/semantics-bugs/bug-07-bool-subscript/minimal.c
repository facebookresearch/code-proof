#include <stdbool.h>

int read_index(int k) {
  int a[2] = {10, 20};
  bool b = k > 0;
  return a[b];
}

// lhl-case: read_index [0]
// lhl-case: read_index [5]
