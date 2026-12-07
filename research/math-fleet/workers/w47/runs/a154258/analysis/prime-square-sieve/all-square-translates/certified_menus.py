"""Read the exact displacement menus covered by the global primality certificate."""
import hashlib
from pathlib import Path

def check_input(path: Path) -> None:
    expected = "62f41573992e28e937c6f07127bcd2317f6b735deea88cf8164561038e1e63e6"
    got = hashlib.sha256(path.read_bytes()).hexdigest()
    if got != expected:
        raise ValueError(f"The global prime certificate covers menu SHA-256 {expected}; supplied file has {got}.")
