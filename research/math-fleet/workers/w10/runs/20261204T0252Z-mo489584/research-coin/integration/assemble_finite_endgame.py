"""Merge the source-bound MO489584 finite, growth, and signed-grid components."""
from hashlib import sha256
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
COIN = HERE.parent
ROOT = COIN.parent
PINS = {
    "counting/GrowthIntegration.lean": "fb1caa4317ea2e38aa6faf304803e3dd1feb1e5f9a2109cf10fdba4c3bca77dd",
    "analytic/AnalyticSigned.lean": "4f2d88b63639ef48c13c3dd116f6c3ab6461b9626bf784b3751c2e560f28fe69",
    "analytic/WordSandwichSuffix.lean": "414dc19fcb12254a1f2bc004c525e5054258d2cd7f34984b4a025db507dfd81c",
    "negative-cubes/SignedDisplayRows.lean": "d64984fbd75b2aaac2dea04819ae197fcc343c566f0f02b59813f4df8faa5a8b",
    "negative-cubes/FinalFiniteEndgame.lean": "84287d906a6426a8cd9cf26400db171b03e4c8f3cb22ef9697818322e8853e7a",
    "prior/statements/mo-489584.lean": "445c58dcf872bdf39f7e880dce8f3639a6d9b78fa49d82325dbb33c6c071bdb9",
}
TARGET = HERE / "FiniteEndgameIntegration.lean"


def digest(data):
    return sha256(data).hexdigest()


def main():
    inputs = {}
    for name, required in PINS.items():
        inputs[name] = (COIN / name).read_bytes()
        if digest(inputs[name]) != required:
            raise ValueError(f"Input changed: {name}")
    growth = inputs["counting/GrowthIntegration.lean"]
    analytic = inputs["analytic/AnalyticSigned.lean"]
    canonical = inputs["prior/statements/mo-489584.lean"]
    shared = inputs["analytic/WordSandwichSuffix.lean"].split(
        b"noncomputable def denomPrefix ", 1)[1].split(b"private theorem fixed_window_filter ", 1)[0]
    shared = b"noncomputable def denomPrefix " + shared
    if [line.split()[line.split().index(b"def") + 1] for line in shared.splitlines()
            if line.startswith(b"noncomputable def ")] != [b"denomPrefix", b"orderedPrefix"]:
        raise ValueError("Unexpected shared definitions")
    if re.findall(rb"^theorem (\w+)", shared, re.MULTILINE) != [b"mem_denomPrefix", b"mem_orderedPrefix"]:
        raise ValueError("Unexpected shared theorems")
    if growth.count(shared) != 1 or analytic.count(shared) != 1:
        raise ValueError("Shared exact definitions or membership lemmas are not byte-identical")
    canonical_defs = canonical.split(b"namespace OMA.S_mo_489584\n", 1)[1].split(b"theorem main :", 1)[0]
    if growth.count(canonical_defs) != 1:
        raise ValueError("The original registered IsRep and UniqueSSR definitions changed")
    header = b"import Mathlib\n\n"
    if not analytic.startswith(header):
        raise ValueError("Unexpected analytic header")
    joined = b""
    pieces = []
    for name, part in (
        ("counting/GrowthIntegration.lean", growth),
        ("analytic/AnalyticSigned.lean", analytic[len(header):].replace(shared, b"")),
        ("negative-cubes/SignedDisplayRows.lean", inputs["negative-cubes/SignedDisplayRows.lean"]),
        ("negative-cubes/FinalFiniteEndgame.lean", inputs["negative-cubes/FinalFiniteEndgame.lean"]),
    ):
        if joined:
            joined += b"\n"
        start = joined.count(b"\n") + 1
        joined += part
        pieces.append({"source": "research-coin/" + name, "source_sha256": PINS[name],
                       "assembled_bytes": len(part), "assembled_sha256": digest(part),
                       "first_line": start, "last_line": joined.count(b"\n")})
    if joined.count(canonical_defs) != 1 or joined.count(shared) != 1:
        raise ValueError("A shared definition occurred more than once")
    if not joined.startswith(growth) or joined[len(growth):].count(b"\nimport "):
        raise ValueError("Unexpected import in the appended source")
    reports = [name.decode() for name in re.findall(rb"^#print axioms ([\w.]+)$", joined, re.MULTILINE)]
    if len(reports) != len(set(reports)) or reports[-1] != "OMA.CoinSignedRows489584.false_of_profile_grid":
        raise ValueError("Duplicate or missing declaration audits")
    TARGET.write_bytes(joined)
    manifest = {
        "path": str(TARGET.relative_to(ROOT)), "sha256": digest(joined), "bytes": len(joined),
        "lines": joined.count(b"\n"), "pieces": pieces, "print_axioms": reports,
        "assembler_sha256": digest(Path(__file__).read_bytes()),
        "canonical_statement_sha256": digest(canonical), "canonical_definitions_sha256": digest(canonical_defs),
        "deduplicated_analytic_declarations": ["denomPrefix","orderedPrefix","mem_denomPrefix","mem_orderedPrefix"],
        "deduplicated_analytic_block_bytes": len(shared), "deduplicated_analytic_block_sha256": digest(shared),
        "assembly": "GrowthIntegration is the unchanged initial prefix. From AnalyticSigned, remove only the initial import Mathlib and the byte-identical four shared declarations. Both later bridge source files are complete and unchanged.",
        "scope": "Research integration input through false_of_profile_grid. Compilation and the official root verdict require separate receipts.",
    }
    (HERE / "FiniteEndgameIntegration-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f'{manifest["sha256"]} {manifest["bytes"]} bytes {manifest["lines"]} lines {len(reports)} axiom reports')


if __name__ == "__main__":
    main()
