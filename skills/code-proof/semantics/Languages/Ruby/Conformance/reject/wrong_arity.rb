# expect-reject: RB_ARITY
def add(x, y)
  x + y
end

def caller(x)
  add(x)
end
