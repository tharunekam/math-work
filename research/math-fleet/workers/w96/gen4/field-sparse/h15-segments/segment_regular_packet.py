"""Render the authenticated regular H15 packet as bounded Lean compilation units.

The seven integer tables and all original 128-row kernel checks are retained.
A balanced decision tree selects each packed word. Coverage of every checked
interval is verified before a manifest may be emitted.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re


SOURCE_SHA256 = "81fc1925680b49ebd15c0d4a2c32b9f10385a99d1667f8646192c4d4d193bdb9"
TABLE_LENGTHS = {
    "inputAt": 32769,
    "powerAt": 33287,
    "liftAt": 33287,
    "rootAt": 33287,
    "regularIndex": 32527,
    "exceptionIndex": 242,
    "ownerAt": 32769,
}
CHECK_BOUNDS = {"cycleStep": 33286, "rootRow": 33287, "regularRow": 32527, "originRow": 32769}
TABLE_PATTERN = re.compile(
    r"private def (\w+)Blocks : Array ℕ := #\[\n  ([\d,\n ]+)\]\n"
    r"def \1 : ℕ → ℕ := packedGet \1Blocks (\d+) (\d+)"
)
CERTIFICATE_PATTERN = re.compile(
    r"private theorem (\w+)_(\d+)_(\d+) : BlockTrue (\w+) (\d+) (\d+) :=\n"
    r"  block_of_all (\w+) (\d+) (\d+) \(by decide \+kernel\)"
)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def name_part(name):
    return name[:1].upper() + name[1:]


def module(imports, description, body):
    prelude = "\n".join(f"import {name}" for name in imports)
    return (
        f"{prelude}\n\n/-! {description} -/\n\nnamespace W96H15Regular\n\n"
        "open W96AffineFieldGraph W96FieldLookup\n"
        "set_option maxRecDepth 3000\nset_option maxHeartbeats 4000000\n\n"
        f"{body.strip()}\n\nend W96H15Regular\n"
    )


def word_tree(words, lo, hi):
    if hi - lo == 1:
        return str(words[lo])
    mid = (lo + hi) // 2
    return f"(if j < {mid} then {word_tree(words, lo, mid)} else {word_tree(words, mid, hi)})"


def pack_table(name, matches):
    raw, width_raw, pack_size_raw = matches
    words = [int(word.strip()) for word in raw.split(",")]
    width, pack_size, length = int(width_raw), int(pack_size_raw), TABLE_LENGTHS[name]
    if pack_size != 128 or width <= 0 or len(words) != (length + pack_size - 1) // pack_size:
        raise ValueError(f"wrong word layout for {name}")
    if any(w.bit_length() > width * min(pack_size, length - i * pack_size)
           for i, w in enumerate(words)):
        raise ValueError(f"packed word exceeds its declared used width in {name}")
    value = (
        f"private def {name}Word (j : ℕ) : ℕ :=\n"
        f"  if j < {len(words)} then {word_tree(words, 0, len(words))} else 0\n\n"
        f"def {name} (i : ℕ) : ℕ :=\n"
        f"  ({name}Word (i / {pack_size}) >>> ({width} * (i % {pack_size}))) % (2 ^ {width})"
    )
    return module(["W96FieldLookup"], f"Packed H15 {name} table from the authenticated packet.", value)


def join(proofs):
    while len(proofs) > 1:
        proofs = [
            f"(join_blocks {proofs[i]} {proofs[i+1]})" if i + 1 < len(proofs) else proofs[i]
            for i in range(0, len(proofs), 2)
        ]
    return proofs[0]


def generate(source, checks_per_module):
    data = source.encode()
    if digest(data) != SOURCE_SHA256 or not 1 <= checks_per_module <= 64:
        raise ValueError("expected the authenticated source and 1–64 checks per module")
    files, manifest, table_modules = {}, {}, []
    tables = list(TABLE_PATTERN.finditer(source))
    if [m[1] for m in tables] != list(TABLE_LENGTHS):
        raise ValueError("source tables differ from the authenticated H15 layout")
    for match in tables:
        name = match[1]
        label = f"W96H15Table{name_part(name)}"
        files[label] = pack_table(name, match.groups()[1:])
        manifest[label + ".lean"] = []
        table_modules.append(label)

    first = source.index("def regularAt", tables[-1].end())
    last = source.index("private theorem ", first)
    rows = source[first:last]
    for predicate in CHECK_BOUNDS:
        marker = f"private def {predicate} :"
        if rows.count(marker) != 1:
            raise ValueError(f"predicate {predicate} not found exactly once")
        rows = rows.replace(marker, f"def {predicate} :")
    files["W96H15RegularTables"] = module(table_modules, "Integer row predicates for H15.", rows)
    manifest["W96H15RegularTables.lean"] = []

    originals = {kind: [] for kind in CHECK_BOUNDS}
    for proof in CERTIFICATE_PATTERN.finditer(source):
        kind, lo, hi, predicate, st, en, checked, start, size = proof.groups()
        if kind not in originals or kind != predicate or kind != checked:
            raise ValueError(f"unexpected check predicate {kind}")
        lo, hi, st, en, start, size = map(int, (lo, hi, st, en, start, size))
        entries = originals[kind]
        if (lo != (entries[-1][1] if entries else 0) or st != start or lo != st
                or hi != en or size != hi-lo or not 0 < size <= 128):
            raise ValueError(f"invalid proof interval in {kind} at {lo}")
        entries.append((lo, hi, proof.group(0)))
    combined = []
    for kind, entries in originals.items():
        if not entries or entries[-1][1] != CHECK_BOUNDS[kind]:
            raise ValueError(f"incomplete proof coverage for {kind}")
        groups, names = [], []
        for i in range(0, len(entries), checks_per_module):
            group = entries[i:i+checks_per_module]
            lo, hi = group[0][0], group[-1][1]
            label = f"W96H15{name_part(kind)}{lo}"
            name = f"{kind}Batch{lo}"
            body = "\n\n".join(row for _, _, row in group)
            local_names = [f"{kind}_{begin}_{end}" for begin, end, _ in group]
            body += f"\n\ntheorem {name} : BlockTrue {kind} {lo} {hi} :=\n  {join(local_names)}"
            files[label] = module(["W96H15RegularTables"], f"H15 {kind} rows {lo} through {hi-1}.", body)
            manifest[label + ".lean"] = [f"W96H15Regular.{name}"]
            groups.append(label)
            names.append(name)
        label = f"W96H15{name_part(kind)}All"
        body = f"theorem {kind}_all : BlockTrue {kind} 0 {CHECK_BOUNDS[kind]} :=\n  {join(names)}"
        files[label] = module(groups, f"All H15 {kind} rows.", body)
        manifest[label + ".lean"] = [f"W96H15Regular.{kind}_all"]
        combined.append(label)

    prime = "private instance : Fact (Nat.Prime 33287) := ⟨by norm_num⟩"
    final = source[source.index("theorem regular_sidon"):source.index("end W96H15Regular")]
    files["W96H15Regular"] = module(combined, "Sidonicity, coverage and sum rejection for H15.",
                                    prime + "\n\n" + final)
    manifest["W96H15Regular.lean"] = [f"W96H15Regular.{n}" for n in
                                      ("regular_sidon", "marks_covered", "rejects_regular")]
    return files, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--checks-per-module", type=int, default=32)
    args = parser.parse_args()
    source = args.original.read_text()
    files, manifest = generate(source, args.checks_per_module)
    args.destination.mkdir(exist_ok=True, parents=True)
    if any(args.destination.iterdir()):
        raise ValueError("destination must be empty")
    hashes = {}
    for name, body in files.items():
        raw = body.encode()
        (args.destination / (name + ".lean")).write_bytes(raw)
        hashes[name + ".lean"] = digest(raw)
    (args.destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    report = {"source_sha256": SOURCE_SHA256, "checks_per_module": args.checks_per_module,
              "tables": TABLE_LENGTHS, "checked_rows": CHECK_BOUNDS, "files": hashes}
    (args.destination / "reproduction.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(TABLE_LENGTHS)} tables, {sum(CHECK_BOUNDS.values())} checked rows, {len(files)} modules")


if __name__ == "__main__":
    main()
