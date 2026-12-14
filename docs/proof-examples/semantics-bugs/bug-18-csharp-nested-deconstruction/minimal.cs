static class NestedDeconstruction {
    static long Depth2(long a, long b) {
        var (x, (y, z)) = (a, (b, a - b));
        return x * 100 + y * 10 + z;
    }
}
// lhl-case: Depth2 [7, 3]
