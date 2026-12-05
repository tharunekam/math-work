"""Read the W116 five-file fork checkout and emit static certificate dependencies."""
import argparse
import collections
import hashlib
import json
import pathlib
import re


BASE = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H1.R1.H2.R1"
SHA256 = {
    "H1": "de4c810f4f08604e3592199005535da714b78c717ee3853d95ff869872338a59",
    "H2": "f9247a71a420c8d9444335094e1700c0ec778fac29a0943d6a41b54cc0307197",
    "H3": "9edef5a7464d9ff2cd321d40f4f32ddc6ad8f4c7c33484a322f1b7365b29347e",
    "H4": "e3a8fef191a08e84273c65b6d0a823b04baa7f6c5b10b71e24f6a8d7406663a1",
    "reduction": "fca929fa59ac5fe171647129c731f47b9820cfcac1b75ac6a27f9b220fbb66b3",
}


def exact_source(path, key):
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != SHA256[key]:
        raise ValueError(f"Wrong source bytes for {key}: {digest}")
    return data.decode()


def tree(source, name):
    """Expand a four-level 8-ary lookup tree in order, including padded zero subtrees."""
    line = re.search(rf"^private def {name} : T8 := (.+)$", source, re.MULTILINE)[1]
    tokens = iter(re.findall(r"0x[0-9a-f]+|\d+|[lnz()]", line))

    def parse(height):
        tok = next(tokens)
        if tok == "z":
            return [0] * (8 ** height)
        assert tok == "("
        tag = next(tokens)
        if tag == "l":
            assert height == 1
            result = [int(next(tokens), 0) for _ in range(8)]
        else:
            assert tag == "n" and height > 1
            result = [word for _ in range(8) for word in parse(height - 1)]
        assert next(tokens) == ")"
        return result

    result = parse(4)
    assert next(tokens, None) is None
    return result


def inspect(source):
    n = int(re.search(r"abbrev batch := checkRows original learned hints (\d+)", source)[1])
    words = tree(source, "originalTable")[:n]
    assert len(words) == n
    counts = collections.Counter(w >> 24 for w in words)
    assert set(counts) <= set(range(22))
    refs = collections.Counter()
    for data in tree(source, "hintTable"):
        while data:
            index = (data & 16383) - 1
            assert index >= 0
            if index < n:
                refs[index] += 1
            data >>= 14
    referenced = collections.Counter()
    for i, total in refs.items():
        referenced[words[i] >> 24] += total
    assert "intro g hp hno5 _ hno6 hcent hflank hsign hpivot" in source
    return {
        "original_rows": n,
        "original_rows_referenced": len(refs),
        "counts_by_family": [sum(counts[i] for i in range(8))] + [counts[i] for i in range(8, 12)],
        "fixed_units_by_tag_12_to_21": [counts[i] for i in range(12, 22)],
        "fixed_unit_hint_references_by_tag_12_to_21": [referenced[i] for i in range(12, 22)],
    }


def canonical_space(text):
    return " ".join(text.split())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=pathlib.Path, help="fork tree at 37d2b9048521ac00ac77a6b6ef202e8cb89cb3e8")
    parser.add_argument("audit_source", type=pathlib.Path, help="CentralPacket.lean")
    args = parser.parse_args()
    source = args.audit_source.read_text()
    packet = canonical_space(re.search(r"def Packet \(g : Table\) : Prop :=(.*?)\n\ndef CentralFour", source, re.S)[1])
    signs = canonical_space(re.search(r"def CentralFour \(g : Table\) : Prop :=(.*?)\n\ndef CentralMiddle", source, re.S)[1])
    reduction = exact_source(args.checkout / "reductions" / (BASE + ".lean"), "reduction")
    packets = [canonical_space(p) for p in re.findall(r"let packet : Prop :=(.*?)\n  let mono", reduction, re.S)]
    assert packets == [packet] * 4 and reduction.count("(" + signs + ") →") == 4
    cases = {}
    for case in ("H1", "H2", "H3", "H4"):
        path = args.checkout / "proofs" / f"{BASE}.{case}.lean"
        cases[case] = inspect(exact_source(path, case))
    print(json.dumps({"source_sha256": SHA256, "matching_case_packet_predicates": len(packets),
                      "matching_central_patterns": 4, "cases": cases}, indent=2))


if __name__ == "__main__":
    main()
