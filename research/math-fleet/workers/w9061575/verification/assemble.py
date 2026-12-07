#!/usr/bin/env python3
"""Assemble worker modules into the one canonical A257926 proof file."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

CANONICAL = "OMAReductions.R_oeis_a257926_R1"
LIMIT = 512 * 1024
HEADER = """import OMAReductions.R_oeis_a257926_R1

/-!
The accepted finite reduction reports a computational search by @goldjoshua81-dev.
This proof independently constructs witnesses for n = 1 through 86. It verifies
primality and exact prime counts in Lean, then applies the one-based definition in
the canonical statement. Legendre's recurrence handles the larger ranks.
-/
"""


def assemble(worker: Path) -> str:
    modules: dict[str, Path] = {}
    for directory in (worker, worker / "legendre", worker / "prime-prefix"):
        for path in directory.glob("*.lean"):
            if path.stem in modules:
                raise ValueError(f"duplicate module {path.stem}: {path}, {modules[path.stem]}")
            modules[path.stem] = path

    seen: set[str] = set()
    visiting: set[str] = set()
    bodies: list[str] = []
    canonical_seen = False

    def visit(name: str) -> None:
        nonlocal canonical_seen
        if name in seen:
            return
        if name in visiting:
            raise ValueError(f"cyclic local import: {name}")
        visiting.add(name)
        body = []
        for line in modules[name].read_text(encoding="utf-8").splitlines():
            matched = re.fullmatch(r"import\s+([A-Za-z0-9_.]+)\s*", line)
            if not matched:
                if line.lstrip().startswith(("import ", "public import ")):
                    raise ValueError(f"unsupported import syntax in {name}: {line}")
                body.append(line)
                continue
            dependency = matched.group(1)
            if dependency == CANONICAL:
                canonical_seen = True
            elif dependency == "Mathlib" or dependency.startswith("Mathlib."):
                continue
            elif dependency in modules:
                visit(dependency)
            else:
                raise ValueError(f"unresolved import {dependency} in {name}")
        visiting.remove(name)
        seen.add(name)
        bodies.append("\n".join(body).strip())

    visit("Solution")
    if not canonical_seen:
        raise ValueError("missing canonical reduction import")
    result = HEADER + "\n" + "\n\n".join(bodies) + "\n"
    size = len(result.encode("utf-8"))
    if size > LIMIT:
        raise ValueError(f"assembled proof is {size} bytes, exceeding {LIMIT}")
    if result.count("theorem OMA.solution : OMA.R_oeis_a257926_R1.H1") != 1:
        raise ValueError("expected exactly one canonical solution declaration")
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--worker", type=Path, default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    source = assemble(args.worker).encode("utf-8")
    args.destination.parent.mkdir(parents=True, exist_ok=True)
    args.destination.write_bytes(source)
    print(f"{sha256(source).hexdigest()}  {args.destination} ({len(source)} bytes)")
