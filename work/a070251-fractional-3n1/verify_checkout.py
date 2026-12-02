"""Offline verification of the exact original proof packet members preserved in Git.

The historical REPRODUCE.md is stored as REPRODUCE_ORIGINAL.md to keep the
additional handoff-specific reproduction instructions intact.
This checks file integrity, not a fresh Lean compiler invocation.
"""
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def check(path, expected):
    actual = digest(path)
    if actual != expected:
        raise SystemExit(f"Hash mismatch: {path}: {actual} != {expected}")
    print("OK", path.relative_to(ROOT))
def main():
    packet = ROOT / "a070251"
    manifest = packet / "MANIFEST.sha256"
    check(manifest, "a4afeb612b3747b3d4459871e5687f2b4f6d014e7c23c7e9f026fbdebb5773cf")
    rows = manifest.read_text(encoding="utf-8").splitlines()
    if len(rows) != 36:
        raise SystemExit("Original manifest must contain 36 rows")
    for line in rows:
        expected, rel = line.split("  ", 1)
        if rel == "REPRODUCE.md":
            rel = "REPRODUCE_ORIGINAL.md"
        check(packet / rel, expected)
    check(ROOT / "manuscript/mathematical-note.md", "a40a40e2b9d4905b530211aad7dc8b76ad431969e87d82f82e34260834c66485")
    check(ROOT / "manuscript/review.md", "b006027f382610516e10e43ac74f0109de1ec876f0bece8392c6043d5067883a")
    check(ROOT / "compliance/verification/receipt.json", "2ca6d95a5e346532ecf982ff79fdaa4c81de32ce88ab2020fbbef98ba63774fc")
    check(ROOT / "compliance/manual-registration.md", "7cf5d1f1e6735ef76aa7c78da2b81ad79264139c46fe23a3fd3bade3f326cbc7")
    frac = ROOT / "fractional/original"
    original = json.loads((frac / "MANIFEST.json").read_text(encoding="utf-8"))
    for name in ("README.md", "exact-search-method.md", "prize-and-novelty-audit.md"):
        check(frac / name, original[name]["sha256"])
    print("All 36 original proof-packet payloads and selected supplementary source records verified.")
    print("This does not prove new acceptance, a new compiler run, or a prize result.")
if __name__ == "__main__":
    main()
