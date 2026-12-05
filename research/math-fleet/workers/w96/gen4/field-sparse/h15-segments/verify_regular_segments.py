"""Independently decode all H15 word decisions and match the original row proofs."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def parse_selection(tokens):
    item = next(tokens)
    if item != "(":
        return int(item)
    if [next(tokens) for _ in range(3)] != ["if", "j", "<"]:
        raise ValueError("unexpected comparison")
    split = int(next(tokens))
    if next(tokens) != "then":
        raise ValueError("missing then")
    left = parse_selection(tokens)
    if next(tokens) != "else":
        raise ValueError("missing else")
    right = parse_selection(tokens)
    if next(tokens) != ")":
        raise ValueError("unbalanced selection")
    return split, left, right


def select(node, i):
    while isinstance(node, tuple):
        threshold, left, right = node
        node = left if i < threshold else right
    return node


def check(original, folder):
    src = original.read_text()
    fingerprint = sha256(src.encode()).hexdigest()
    assert fingerprint == "81fc1925680b49ebd15c0d4a2c32b9f10385a99d1667f8646192c4d4d193bdb9"
    proof = re.compile(r"private theorem \w+_\d+_\d+ : BlockTrue \w+ \d+ \d+ :=\n"
                       r"  block_of_all \w+ \d+ \d+ \(by decide \+kernel\)")
    original_proofs = proof.findall(src)
    reproduced = []
    for path in folder.glob("*.lean"):
        reproduced.extend(proof.findall(path.read_text()))
    assert sorted(original_proofs) == sorted(reproduced) and len(set(reproduced)) == 1034

    report = json.loads((folder / "reproduction.json").read_text())
    tables, words_checked, values_checked = 0, 0, 0
    names = re.findall(r"private def (\w+)Blocks : Array ℕ :=", src)
    assert set(names) == set(report["tables"])
    for name in names:
        original_table = re.search(r"private def " + name + r"Blocks : Array ℕ := #\[([^\]]+)\]\n"
                                   r"def " + name + r" : ℕ → ℕ := packedGet \w+ (\d+) (\d+)", src)
        words = [int(s.strip()) for s in original_table[1].split(",")]
        width, per = map(int, original_table.groups()[1:])
        path = folder / ("W96H15Table" + name[:1].upper() + name[1:] + ".lean")
        rendered = path.read_text()
        tree = re.search(r"\n  if j < (\d+) then (.+) else 0\n\ndef", rendered)
        assert int(tree[1]) == len(words)
        tokens = iter(re.findall(r"\d+|then|else|if|j|[<()]", tree[2]))
        parsed = parse_selection(tokens)
        assert next(tokens, None) is None
        assert all(select(parsed, j) == w for j, w in enumerate(words))
        extractor = re.search(r"Word \(i / (\d+)\) >>> \((\d+) \* \(i % (\d+)\)\)\) % \(2 \^ (\d+)\)",
                              rendered)
        assert tuple(map(int, extractor.groups())) == (per, width, per, width)
        mask = (1 << width) - 1
        for x in range(report["tables"][name] + 2*per):
            j, b = divmod(x, per)
            old = words[j] if j < len(words) else 0
            new = select(parsed,j) if j < int(tree[1]) else 0
            assert ((old >> (b*width)) & mask) == ((new >> (b*width)) & mask)
            values_checked += 1
        words_checked += len(words)
        tables += 1
    final = src[src.index("theorem regular_sidon"):src.index("end W96H15Regular")].strip()
    assert final in (folder / "W96H15Regular.lean").read_text()
    hashes = {p.name: sha256(p.read_bytes()).hexdigest() for p in folder.glob("*.lean")}
    assert report["files"] == hashes
    return dict(original=fingerprint, modules=len(hashes), tables=tables, words=words_checked,
                values_with_padding=values_checked, kernel_checks=len(reproduced),
                checked_rows=sum(report["checked_rows"].values()),
                reference_report=sha256((folder / "reproduction.json").read_bytes()).hexdigest())


if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1]), Path(sys.argv[2])), indent=2, sort_keys=True))
