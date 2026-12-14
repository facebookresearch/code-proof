func entries(_ xs: [Int]) -> Int {
    var s = 0
    for entry in xs { s += entry }
    return s
}
// lhl-case: entries [[1, 2, 3]]
