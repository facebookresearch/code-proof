"""Deterministically generates Ruby programs from a seed, writing development .rb files directly to the output directory while isolating held-out programs (SHA-256 divisible by 5) under holdout/ with their hashes recorded in holdout/hashes.txt."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

CASES = ((0, 0), (2, -3), (-2, 4), (3, 1))
CONSTANTS = (-7, -3, -1, 1, 3, 7)


def program(seed: int, index: int) -> str:
    natural_seed = 2 * seed if seed >= 0 else -2 * seed - 1
    total = natural_seed + index
    tag = total * (total + 1) // 2 + index
    value = CONSTANTS[tag % len(CONSTANTS)]
    mode = index % 5
    if mode == 0:
        body = f"""def check(a, b)
  x = a + b + ({tag})
  y = -b
  z = x - y
  z
end
"""
    elif mode == 1:
        body = f"""def check(a, b)
  if a < b
    return {value + tag}
  elsif a == b
    return b + ({value + tag})
  else
    b - ({value - tag})
  end
end
"""
    elif mode == 2:
        body = f"""def check(a, b)
  if a
    return b + ({value + tag})
  elsif false
    return {value + tag}
  elsif nil
    return b - ({value - tag})
  else
    {value + tag}
  end
end
"""
    elif mode == 3:
        other = CONSTANTS[(tag // len(CONSTANTS)) % len(CONSTANTS)]
        body = f"""def helper(x)
  y = x + ({other + tag})
  y
end

def check(a, b)
  x = helper(a)
  helper(x) - helper(b)
end
"""
    else:
        body = f"""def check(a, b)
  x = a + ({tag})
  if a < 0
    x = b - ({value - tag})
    return x
  elsif a == 0
    return b + ({value + tag})
  end
  x = x + b
  x - ({value - tag})
end
"""
    calls = "".join(
        f"# lhl-case: check {json.dumps(list(args))}\n" for args in CASES
    )
    return calls + body


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--count", type=int, required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    if args.count < 1:
        raise SystemExit(2)

    root = Path(args.out)
    held = root / "holdout"
    root.mkdir(parents=True, exist_ok=True)
    held.mkdir(parents=True, exist_ok=True)
    stem = f"ruby_{args.seed}_"
    for directory in (root, held):
        for old in directory.glob(f"{stem}*.rb"):
            old.unlink()

    hashes = []
    for index in range(args.count):
        name = f"{stem}{index:04d}.rb"
        source = program(args.seed, index)
        digest = hashlib.sha256(source.encode("utf-8")).hexdigest()
        is_held = int(digest, 16) % 5 == 0
        destination = held if is_held else root
        (destination / name).write_bytes(source.encode("utf-8"))
        if is_held:
            hashes.append(digest)
    (held / "hashes.txt").write_bytes("".join(f"{item}\n" for item in hashes).encode("ascii"))


if __name__ == "__main__":
    main()
