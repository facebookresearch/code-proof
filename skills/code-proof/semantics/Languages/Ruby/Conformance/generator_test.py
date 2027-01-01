"""Tests for Ruby generation verifying same-seed reproducibility, 5-way SHA-256 splitting, holdout path and hash recording, dev-only CI globs, and marker-stripped program body duplicate detection within seeds, across seeds, and between dev and holdout."""

from __future__ import annotations

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
GENERATOR = HERE / "generators" / "gen.py"


def snapshot(root: Path) -> dict[str, bytes]:
    return {
        path.relative_to(root).as_posix(): path.read_bytes()
        for path in root.rglob("*")
        if path.is_file()
    }


def generate(seed: int, count: int, destination: Path) -> None:
    subprocess.run(
        [sys.executable, str(GENERATOR), "--seed", str(seed), "--count", str(count), "--out", str(destination)],
        check=True,
        stdout=subprocess.DEVNULL,
    )


def body(path: Path) -> tuple[str, ...]:
    return tuple(
        line for line in path.read_text(encoding="utf-8").splitlines()
        if not line.startswith("# lhl-case:")
    )


def main() -> None:
    count = 40
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        first = base / "first"
        second = base / "second"
        generate(1729, count, first)
        generate(1729, count, second)
        assert snapshot(first) == snapshot(second)

        development = sorted(first.glob("*.rb"))
        held = sorted((first / "holdout").glob("*.rb"))
        hash_path = first / "holdout" / "hashes.txt"
        raw_hashes = hash_path.read_bytes()
        hashes = raw_hashes.decode("ascii").splitlines()
        dev_hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in development]
        held_hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in held]
        assert development and held
        assert len(development) + len(held) == count
        assert hashes == held_hashes
        assert b"\r" not in raw_hashes
        assert all(int(digest, 16) % 5 != 0 for digest in dev_hashes)
        assert all(int(digest, 16) % 5 == 0 for digest in held_hashes)
        assert not set(dev_hashes) & set(hashes)
        assert set(first.glob("*.rb")) == set(development)

        ci_parent = base / "ci"
        dev_files = []
        held_files = []
        for seed in (1, 10):
            seed_output = ci_parent / str(seed)
            generate(seed, 15, seed_output)
            seed_dev = sorted(seed_output.glob("*.rb"))
            seed_held = sorted((seed_output / "holdout").glob("*.rb"))
            hash_path = seed_output / "holdout" / "hashes.txt"
            raw_seed_hashes = hash_path.read_bytes()
            seed_hashes = raw_seed_hashes.decode("ascii").splitlines()
            seed_dev_hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in seed_dev]
            actual_hashes = [hashlib.sha256(path.read_bytes()).hexdigest() for path in seed_held]
            assert len(seed_dev) + len(seed_held) == 15
            assert (len(seed_dev), len(seed_held)) == ({1: (14, 1), 10: (11, 4)}[seed])
            assert seed_hashes == actual_hashes
            assert b"\r" not in raw_seed_hashes
            assert all(int(digest, 16) % 5 != 0 for digest in seed_dev_hashes)
            assert all(int(digest, 16) % 5 == 0 for digest in actual_hashes)
            dev_files.extend(seed_dev)
            held_files.extend(seed_held)

        ci_inputs = set(ci_parent.glob("*/*.rb"))
        assert ci_inputs == set(dev_files)
        assert len(dev_files) + len(held_files) == 30
        assert len(dev_files) == 25
        assert len(held_files) == 5
        dev_bodies = [body(path) for path in dev_files]
        held_bodies = [body(path) for path in held_files]
        assert len(set(dev_bodies)) == len(dev_files)
        assert len(set(held_bodies)) == len(held_files)
        assert not set(dev_bodies) & set(held_bodies)
        assert not set(ci_parent.glob("*/holdout/*.rb")) & ci_inputs


if __name__ == "__main__":
    main()
