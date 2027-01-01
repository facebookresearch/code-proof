from __future__ import annotations

import hashlib
import json
import os
import subprocess
import shutil
import tomllib
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
PIN_FILE = ROOT / "oracle.toml"


def load_pin() -> tuple[Path, dict[str, Any]]:
    with PIN_FILE.open("rb") as stream:
        return PIN_FILE, tomllib.load(stream)


def ruby_executable() -> str:
    requested = os.environ.get("LEANSEM_RUBY", "ruby")
    found = shutil.which(requested) if not Path(requested).is_absolute() else requested
    if not found or not Path(found).is_file():
        raise RuntimeError("pinned Ruby executable is unavailable")
    return str(Path(found).resolve())


def runtime_identity() -> dict[str, str]:
    _, pin = load_pin()
    ruby = ruby_executable()
    script = "require \"prism\"; print JSON.generate({engine: RUBY_ENGINE, version: RUBY_VERSION, revision: RUBY_REVISION, platform: RUBY_PLATFORM, prism: Prism::VERSION})"
    proc = subprocess.run([ruby, *pin["flags"], "-rjson", "-e", script], capture_output=True, text=True, timeout=10, env=pin["env"])
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr.strip() or "pinned Ruby identity command failed")
    actual = json.loads(proc.stdout)
    expected = {"engine": "ruby", "version": str(pin["version"]), "revision": str(pin["revision"]), "platform": str(pin["platform"]), "prism": str(pin["prism"])}
    if actual != expected:
        raise RuntimeError(f"Ruby pin mismatch: expected {expected}, got {actual}")
    return {**actual, "binary_sha256": hashlib.sha256(Path(ruby).read_bytes()).hexdigest()}


def pin_digest() -> str:
    return hashlib.sha256(PIN_FILE.read_bytes()).hexdigest()
