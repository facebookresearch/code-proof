# lhl-case: always_true [0]
# lhl-case: always_false [0]
# lhl-case: parenthesized [3]
def always_true(x)
  if true
    1
  else
    0
  end
end

def always_false(x)
  if false
    1
  else
    0
  end
end

def parenthesized(x)
  (x + 2)
end
