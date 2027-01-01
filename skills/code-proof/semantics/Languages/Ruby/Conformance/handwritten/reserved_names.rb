# lhl-case: puts [2]
# lhl-case: __send__ [3]
def puts(x)
  x + 7
end

def __send__(x)
  x + 9
end
