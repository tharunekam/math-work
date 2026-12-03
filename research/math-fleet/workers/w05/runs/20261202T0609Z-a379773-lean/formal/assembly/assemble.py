"""Rebuild the single-file corrected A379773 proof from its local Lean modules."""
from __future__ import annotations
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SOURCE_MODULE = "OMAStatements.S_oeis_a379773"
OUTPUT = ROOT / "standalone" / "CorrectedA379773.lean"
MANIFEST = OUTPUT.with_suffix(".inputs.json")
ROW = re.compile(r"^def row(\d+) : Row := ⟨(\d+), (\d+), (\[[\d, ]+\])⟩$", re.M)


def digest(data):
    return sha256(data).hexdigest()


def separate_imports(text):
    lines = text.splitlines(keepends=True)
    names = []
    while lines and lines[0].startswith("import "):
        names.append(lines.pop(0).strip().removeprefix("import "))
    return names, "".join(lines).strip() + "\n"


def assemble():
    seen = set()
    pending = set()
    chunks = []
    inputs = []
    row_values = {}
    imports = set()

    def include(name):
        if name in seen:
            return
        if name in pending:
            raise ValueError(f"cyclic imports at {name}")
        pending.add(name)
        path = ROOT / (name + ".lean")
        data = path.read_bytes()
        dependencies, body = separate_imports(data.decode("utf-8"))
        for dependency in dependencies:
            if dependency in {SOURCE_MODULE, "Mathlib"}:
                imports.add(dependency)
            else:
                include(dependency)
        if re.fullmatch(r"BankRows\d\d", name):
            include("assembly/CompactRows")
            for row in list(ROW.finditer(body)):
                n, value, score, es = row.groups()
                old = (
                    f"theorem row{n}_valid : row{n}.Valid := by\n"
                    f"  change Admissible {es} ∧ value {es} = {value} ∧ score {es} = {score}\n"
                    "  refine ⟨by decide +kernel, ?_, by decide +kernel⟩\n"
                    f"  change valueFrom 0 {es} = {value}\n"
                    "  rw [valueFrom_cached 0 _ (by decide)]\n"
                    "  decide +kernel"
                )
                if body.count(old) != 1 or int(n) in row_values:
                    raise ValueError(f"unrecognized or duplicate row certificate {n}")
                row_values[int(n)] = row.group()
                new = f"theorem row{n}_valid : row{n}.Valid := Row.valid_of_cached row{n} (by decide +kernel)"
                body = body.replace(old, new)
        chunks.append(body)
        inputs.append(dict(path=path.relative_to(ROOT).as_posix(), bytes=len(data),
                           sha256=digest(data), embedded_body_sha256=digest(body.encode())))
        seen.add(name)
        pending.remove(name)

    include("Full")
    assert set(row_values) == set(range(596))
    assert imports == {"Mathlib", SOURCE_MODULE}
    joined = f"import {SOURCE_MODULE}\nimport Mathlib\n\n" + "\n".join(chunks)
    decoded = {int(m.group(1)): m.group(0) for m in ROW.finditer(joined)}
    assert decoded == row_values
    encoded = joined.encode("utf-8")
    assert len(encoded) <= 512 * 1024
    statement = ROOT / "OMAStatements" / "S_oeis_a379773.lean"
    # Check numeric row identity against the independent JSON table used by the
    # matrix of finite searches. The Lean row declarations themselves are kept verbatim.
    bank = json.loads((ROOT / "bank-data.json").read_text())
    rows = bank["values"] if isinstance(bank, dict) else bank
    assert len(rows) == len(decoded)
    for i, record in enumerate(rows):
        if isinstance(record, dict):
            a, b, e = record["amount"], record["benefit"], record["exponents"]
        else:
            a, b, e = record
        m = ROW.fullmatch(decoded[i])
        assert int(m[2]) == int(a) and int(m[3]) == int(b) and json.loads(m[4]) == e
    manifest = {
        "target": "Corrected sharp tail of positive OEIS A379773 records",
        "output": OUTPUT.relative_to(ROOT).as_posix(),
        "bytes": len(encoded), "lines": joined.count("\n"), "sha256": digest(encoded),
        "sources": inputs,
        "original_statement": {
            "module": SOURCE_MODULE, "sha256": digest(statement.read_bytes()),
        },
        "row_count": len(decoded),
        "row_declaration_sha256": digest(("\n".join(decoded[i] for i in range(len(decoded)))+"\n").encode()),
        "transformation": ("All 596 witness-row declarations are unchanged. The row validity proof "
                           "invokes one shared checked lemma with an ordinary kernel decision on the "
                           "same length, admissibility, value, and score conditions."),
        "scope": ("The new assertions are A379773.corrected_tail, corrected_indexed_tail, "
                  "sharp_boundary_record, and sharp_boundary_not_powerful. The registered "
                  "statement with its original index threshold is imported for its definitions."),
    }
    return encoded, (json.dumps(manifest, indent=2, ensure_ascii=False)+"\n").encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="compare to the existing standalone and manifest")
    args = parser.parse_args()
    contents, manifest = assemble()
    if args.check:
        if OUTPUT.read_bytes() != contents or MANIFEST.read_bytes() != manifest:
            raise SystemExit("Standalone or manifest differs from its current inputs")
    else:
        OUTPUT.parent.mkdir(exist_ok=True)
        OUTPUT.write_bytes(contents)
        MANIFEST.write_bytes(manifest)
    print(f"{digest(contents)}  {len(contents)} bytes  {OUTPUT.name}")
