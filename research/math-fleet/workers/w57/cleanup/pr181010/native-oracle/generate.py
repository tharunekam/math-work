"""Generate closed Lean 4.33.1 theorems from the exact submitted Alspach certificate words."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
EXPECTED = "d6b8281555b343f11230069207c79890082fc31055cad17f563619415df4f525"
CASES = re.compile(
    r"private theorem case(\d+) : Realizes (\d+) \(shape (\d+) (\d+) (\d+) (\d+) (\d+)\) :="
    r"\s+verify_sound (\d+) ⟨(\d+),(\d+),(\d+),(\d+)⟩\s+\[([\d,\s]+)\] \(by decide \+kernel\)"
)

def lean_list(items):
    return "".join("List.cons " + item + " (" for item in items) + "List.nil" + ")" * len(items)

def read_rows(candidate):
    raw = candidate.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED
    src = raw.decode()
    rows = []
    for match in CASES.finditer(src):
        index, order, shape_order, *rest = map(int, match.groups()[:-1])
        signature, verifier_order, verifier_signature = rest[:4], rest[4], rest[5:]
        assert order == shape_order == verifier_order and signature == verifier_signature
        words = [field.strip() for field in match[13].split(",")]
        assert all(word.isdecimal() for word in words)
        rows.append((order, index, signature, words))
    assert len(rows) == src.count("private theorem case") == 462
    for order, count in ((22, 117), (24, 120), (26, 225)):
        assert [row[1] for row in rows if row[0] == order] == list(range(count))
    return rows

def theorem(row, expected="true", words=None, name=None):
    order, index, signature, original_words = row
    label = name or f"order{order}_case{index:03d}"
    arguments = " ".join(map(str, [order, *signature]))
    payload = lean_list(original_words if words is None else words)
    return (f"theorem {label} : Eq (AlspachOracle.valid {arguments} ({payload})) {expected}  "
            f":= Eq.refl {expected}\n#print axioms {label}\n")

def generated(candidate, group, original):
    rows = read_rows(candidate)
    header = (HERE / "Oracle.lean").read_text()
    if not original:
        header = header.replace("import Init.Prelude\n", "import Init.Prelude\n\nset_option exponentiation.threshold 1024\n")
    for start in range(0, len(rows), group):
        block = rows[start:start + group]
        first = block[0]
        yield f"order{first[0]}_case{first[1]:03d}", header + "\n" + "\n".join(map(theorem, block))

    keys = (HERE / "Keys.lean").read_text()
    for order in (22, 24, 26):
        signature_list = ["(AlspachOracle.keyCode " + " ".join(map(str, sig)) + ")"
                          for n, _, sig, _ in rows if n == order]
        label = f"complete_signatures_{order}"
        yield label, (header + keys + f"def listed : List Nat := {lean_list(signature_list)}\n"
                      f"theorem {label} : Eq (AlspachOracle.shapeKeys {order}) listed := Eq.refl listed\n"
                      f"#print axioms {label}\n")

    row = rows[0]
    words = row[3]
    base = 32 * 32
    controls = [
        ("repeated_vertex", ["0", *words[1:]]),
        ("forbidden_matching_edge", [str(int(words[0]) // base * base + 32), *words[1:]]),
        ("duplicate_cycle", [words[0], words[0], *words[2:]]),
        ("missing_cycle", words[:-1]),
        ("extra_cycle", [*words, words[-1]]),
    ]
    yield "negative_controls", header + "\n" + "\n".join(theorem(row, "false", ws, name) for name, ws in controls)
    yield "deliberate_false_assertion", header + "\n" + theorem(row, "true", controls[0][1], "invalid_positive_claim")

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--group", type=int, default=8)
    parser.add_argument("--original", action="store_true", help="Use the initial native run's default exponentiation threshold")
    args = parser.parse_args()
    assert args.group > 0
    args.output.mkdir(parents=True, exist_ok=True)
    for name, src in generated(args.candidate, args.group, args.original):
        target = args.output / (name + ".lean")
        target.write_bytes(src.encode())

if __name__ == "__main__":
    main()
