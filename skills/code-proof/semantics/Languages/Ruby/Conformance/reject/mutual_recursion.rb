# expect-reject: RB_RECURSION
def first(x)
  second(x)
end

def second(x)
  first(x)
end
