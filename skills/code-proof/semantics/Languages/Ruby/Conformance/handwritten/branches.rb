# lhl-case: choose [0]
# lhl-case: choose [4]
# lhl-case: choose [-2]
# lhl-case: compare [2,4]
# lhl-case: compare [5,1]
# lhl-case: equal [5,5]
# lhl-case: equal [5,2]
def choose(x)
  if x
    return 13
  else
    8
  end
end

def compare(x, y)
  if x < y
    1
  else
    0
  end
end

def equal(x, y)
  if x == y
    1
  else
    0
  end
end
