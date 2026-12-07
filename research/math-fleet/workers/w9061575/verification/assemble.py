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


OPTION = re.compile(r"^set_option\s+(\S+)\s+(\S+)\s*(in)?\s*$")
SCOPABLE = {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
DECL = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|example)\b")


def scope_options(lines: list[str]) -> list[str]:
    """Translate command-wide settings into the declaration-local form accepted by OMA."""
    out: list[str] = []
    active: dict[str, str] = {}
    scopes: list[dict[str, str]] = []
    for line in lines:
        setting = OPTION.fullmatch(line)
        if setting:
            key, value, scoped = setting.groups()
            if key not in SCOPABLE or not value.isdecimal():
                raise ValueError(f"option outside the canonical verifier policy: {line}")
            if not scoped:
                active[key] = value
                continue
        if re.match(r"^(?:namespace|(?:noncomputable\s+)?section)(?:\s|$)", line):
            scopes.append(active.copy())
        if re.match(r"^end(?:\s|$)", line) and scopes:
            active = scopes.pop()
        if active and DECL.match(line):
            pos = len(out)
            local: set[str] = set()
            while pos:
                previous = out[pos - 1].strip()
                scoped = OPTION.fullmatch(previous)
                if not previous or previous.startswith("@["):
                    pos -= 1
                elif scoped and scoped.group(3):
                    local.add(scoped.group(1))
                    pos -= 1
                elif previous.endswith("-/"):
                    first = pos - 1
                    while first and not out[first].lstrip().startswith("/-"):
                        first -= 1
                    if not out[first].lstrip().startswith("/-"):
                        break
                    pos = first
                else:
                    break
            settings = [f"set_option {k} {v} in" for k, v in active.items() if k not in local]
            # Put settings immediately before any documentation / already-local settings.
            while pos < len(out) and not out[pos].strip():
                pos += 1
            out[pos:pos] = settings
        out.append(line)
    return out


def assemble(worker: Path, entry: str = "Solution", *, coarse_prefix: bool = False, fold_basis: bool = False) -> str:
    modules: dict[str, Path] = {}
    for directory in (worker, worker / "legendre", worker / "byte-sieve"):
        for path in directory.glob("*.lean"):
            if path.stem in modules:
                raise ValueError(f"duplicate module {path.stem}: {path}, {modules[path.stem]}")
            modules[path.stem] = path

    if fold_basis:
        modules["FoldBasis"] = worker / "verification" / "fold-basis" / "FoldBasis.lean"

    if coarse_prefix:
        modules["PrimePrefix"] = modules["CoarseAlias"]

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
            if fold_basis and name == "FoldRank" and dependency == "ShortRank":
                dependency = "FoldBasis"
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
        bodies.append(f"section From{name}\n" + "\n".join(scope_options(body)).strip() + f"\nend From{name}")

    visit(entry)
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
    parser.add_argument("--entry", default="Solution", help="proof module containing the exact registered solution")
    parser.add_argument("--coarse-prefix", action="store_true", help="verify 64-bit prime-count boundaries")
    parser.add_argument("--fold-basis", action="store_true",
                        help="use just the terminal Legendre lemmas needed by the finite-sum proof")
    args = parser.parse_args()
    source = assemble(args.worker, args.entry, coarse_prefix=args.coarse_prefix, fold_basis=args.fold_basis).encode("utf-8")
    args.destination.parent.mkdir(parents=True, exist_ok=True)
    args.destination.write_bytes(source)
    print(f"{sha256(source).hexdigest()}  {args.destination} ({len(source)} bytes)")
