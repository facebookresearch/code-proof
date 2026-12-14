// Declaring is what `var (x, (y, z)) = e` does, while
// `(x, (y, z)) = e` assigns existing locals. The value is
// evaluated once and the targets follow left to right (a local
// named twice finishes with the later element): deconstruction of a value
// tuple into nested tuples of locals and discards.
using System;
using System.Collections.Generic;

static class NestedDeconstruction {
    static long Depth2(long a, long b) {
        var (x, (y, z)) = (a, (b, a - b));
        return x * 100 + y * 10 + z;
    }

    static long Depth3(long a) {
        var (p, (q, (r, s))) = (a, (a + 1, (a + 2, a + 3)));
        return p + q * 10 + r * 100 + s * 1000;
    }

    static long Discards(long a, long b) {
        var (x, (_, z)) = (a, (b, a * b));
        var (_, (w, _)) = (0L, (b + 1, 0L));
        return x + z + w;
    }

    static long Existing(long a, long b) {
        long x = 0, y = 0, z = 0;
        (x, (y, z)) = (b, (a, a + b));
        return x * 100 + y * 10 + z;
    }

    static long Repeated(long a, long b) {
        long x = 0;
        (x, (x, _)) = (a, (b, 0L));
        return x;
    }

    static long Mixed(int a, bool c) {
        var (i, (flag, j)) = (a, (c, (long)a * 2));
        return flag ? i + j : i - j;
    }
}
// lhl-case: Depth2 [7, 3]
// lhl-case: Depth2 [-9223372036854775808, 0]
// lhl-case: Depth3 [1]
// lhl-case: Discards [3, 4]
// lhl-case: Existing [2, 5]
// lhl-case: Repeated [1, 2]
// lhl-case: Mixed [5, true]
// lhl-case: Mixed [5, false]
