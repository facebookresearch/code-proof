# lhl-case: compare [2,2]
# lhl-case: call_pair [7,2]
def compare(x, y)
  if x < y
    1
  else
    0
  end
end

def pair_delta(x, y)
  x - y
end

def call_pair(x, y)
  pair_delta(x, y)
end
