"""Assemble the exact MO 270482 submission from its local Lean import closure."""
import argparse
import hashlib
import re
from pathlib import Path

WORKER = Path(__file__).resolve().parents[1]
LEMMAS = WORKER / "lemmas"
TARGET = WORKER / "proofs" / "mo-270482.lean"
ENTRY = "TableauxSolution"
STATEMENT = "OMAStatements.S_mo_270482"
IMPORT = re.compile(r"^import\s+([\w.]+)\s*$")
HEADER = (
    "import OMAStatements.S_mo_270482\n"
    "import Mathlib\n\n"
    "/-!\n"
    "A fixed-shape bijection for tableaux inside a rectangle. The bounded slides follow\n"
    "Christian Krattenthaler's direct hook-content algorithm (arXiv:math/9807068).\n"
    "Its separated integer labels give the ordinary distinct-label correspondence.\n"
    "The final maps compare hook-length fibers, split a rectangle labeling, and cancel\n"
    "a common finite decoration by a matching supported on the original equivalence.\n"
    "The registered question is due to Piotr Śniady and Greta Panova (arXiv:1705.07604).\n"
    "-/\n\n"
)


def assemble(directory=LEMMAS):
    blocks = []
    visited = set()
    pending = set()
    saw_statement = False

    def visit(name):
        nonlocal saw_statement
        if name in visited:
            return
        if name in pending:
            raise ValueError(f"cyclic import at {name}")
        pending.add(name)
        source = (directory / f"{name}.lean").read_text("utf-8")
        body = []
        for line in source.splitlines():
            match = IMPORT.fullmatch(line)
            if match is None:
                body.append(line)
                continue
            dependency = match[1]
            if (directory / f"{dependency}.lean").is_file():
                visit(dependency)
            elif dependency == STATEMENT:
                saw_statement = True
            elif not (dependency == "Mathlib" or dependency.startswith(("Mathlib.", "Lean.", "Init.", "Std."))):
                raise ValueError(f"unknown dependency {dependency} in {name}")
        blocks.append((name, "\n".join(body).strip()))
        pending.remove(name)
        visited.add(name)

    visit(ENTRY)
    if not saw_statement:
        raise ValueError("the original OMA statement is missing")
    source = HEADER + "\n\n".join(body for _, body in blocks) + "\n"
    signature = "theorem OMA.solution : type_of% @OMA.S_mo_270482.main"
    if source.count(signature) != 1:
        raise ValueError("expected exactly one root theorem with the canonical signature")
    return source, blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="require equality with the archived submission")
    parser.add_argument("--lines", action="store_true", help="print the module-to-submission line mapping")
    parser.add_argument("--output", type=Path, default=TARGET)
    args = parser.parse_args()
    source, blocks = assemble()
    encoded = source.encode("utf-8")
    if args.check:
        if args.output.read_bytes() != encoded:
            raise SystemExit("archived source differs from its Lean modules")
    else:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_bytes(encoded)
    if args.lines:
        line = HEADER.count("\n") + 1
        for name, body in blocks:
            print(f"{line:6d} {name}")
            line += body.count("\n") + 2
    print(f"{len(blocks)} modules, {len(encoded)} bytes, sha256 {hashlib.sha256(encoded).hexdigest()}")


if __name__ == "__main__":
    main()
