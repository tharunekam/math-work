"""Encode the same physical trees as natural numbers for the upstream source gate."""

from pathlib import Path
import hashlib
import json


root = Path(__file__).resolve().parent
inputs = json.loads((root / "cases.json").read_bytes())
trees = []
partitions = set()


def decode_text(program):
    position = 0

    def read():
        nonlocal position
        tag = program[position]
        position += 1
        if tag == "0":
            size = ord(program[position]) - 48
            position += 1
            widths = tuple(ord(char) - 48 for char in program[position:position + size])
            position += size
            assert len(widths) == size and sum(widths) == 45
            partitions.add(widths)
            return widths
        return [ord(tag) - 4, read(), read()]

    tree = read()
    assert position == len(program)
    return tree


for word, upper, program in inputs:
    trees.append((word, upper, decode_text(program)))

dictionary = sorted(partitions)
indices = {widths: index for index, widths in enumerate(dictionary)}
leaf_bits = max(1, (len(dictionary) - 1).bit_length())


def encode(tree):
    if isinstance(tree, tuple):
        return indices[tree] << 1, leaf_bits + 1
    site, omitted, selected = tree
    left, left_bits = encode(omitted)
    right, right_bits = encode(selected)
    return ((site - 45) << 1) | 1 | (left << 7) | (right << (7 + left_bits)), 7 + left_bits + right_bits


def decode_number(code, fuel=64):
    assert fuel > 0 and code > 0
    if code % 2 == 0:
        index = (code >> 1) & ((1 << leaf_bits) - 1)
        assert index < len(dictionary)
        return dictionary[index], code >> (leaf_bits + 1)
    site = 45 + ((code >> 1) & 63)
    assert site < 90
    omitted, rest = decode_number(code >> 7, fuel - 1)
    selected, rest = decode_number(rest, fuel - 1)
    return [site, omitted, selected], rest


rows = []
for word, upper, tree in trees:
    code, bits = encode(tree)
    code |= 1 << bits
    decoded, remaining = decode_number(code)
    assert decoded == tree and remaining == 1
    rows.append([word, upper, hex(code)])

data = {"leaf_bits": leaf_bits, "partitions": dictionary, "rows": rows}
packed = json.dumps(data, separators=(",", ":")).encode()
(root / "numeric.json").write_bytes(packed)
receipt = {
    "exit_status": 0,
    "cases": len(rows),
    "distinct_partitions": len(dictionary),
    "leaf_bits": leaf_bits,
    "json_bytes": len(packed),
    "hexadecimal_digits": sum(len(row[2]) - 2 for row in rows),
    "data_sha256": hashlib.sha256(packed).hexdigest(),
    "input_sha256": hashlib.sha256((root / "cases.json").read_bytes()).hexdigest(),
    "encoder_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "scope": "Every natural-number stream decodes to its exact original physical certificate and sentinel.",
}
(root / "numeric-check.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
