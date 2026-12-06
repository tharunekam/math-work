"""Materialize the retained row blocks and compare them to the original packed Lean data."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from geodesic_surplus import encoded_column, field


def constant(value):
    return hex(value) if value else "0"


def lookup(values, render, default, depth=0):
    def split(left, right, level):
        pad = " " * level
        if all(value == default for value in values[left:right]):
            return pad + render(default)
        if right == left + 1:
            return pad + render(values[left])
        mid = (left + right) // 2
        return (pad + f"if i < {mid} then\n" + split(left, mid, level + 2)
                + "\n" + pad + "else\n" + split(mid, right, level + 2))

    pad = " " * depth
    return (pad + f"if i < {len(values)} then\n" + split(0, len(values), depth + 2)
            + "\n" + pad + "else " + render(default))


def rows(source, plan):
    live = {i for low, high in plan["live_ranges"] for i in range(low, high + 1)}
    header = encoded_column(source, "blockLength")
    start = encoded_column(source, "blockStart")
    original, = re.findall(r"^private def blockData : ℕ := (0x[0-9a-f]+)$", source, flags=re.M)
    payload = int(original, 16)
    n = plan["source_rows"]
    expected = [0] * n
    blocks = []
    total = 0
    for group in range((n + 15) // 16):
        desc = header(group)
        width = desc % 16
        cursor, end = start(group), start(group + 1)
        retained = []
        for offset in range(16):
            count = field(desc, 4 + offset * width, width)
            available = max(0, min(count, end - cursor))
            index = 16 * group + offset
            raw = field(payload, cursor, available)
            value = raw if index in live else 0
            if index < n:
                expected[index] = value
            cursor += count
            retained.append(value)
        lengths = [value.bit_length() for value in retained]
        new_width = max(lengths).bit_length()
        desc = new_width
        new_payload = 0
        cursor = 0
        for i, (length, value) in enumerate(zip(lengths, retained)):
            desc |= length << (4 + i * new_width)
            new_payload |= value << cursor
            cursor += length
        total += cursor
        blocks.append((desc, new_payload))
    for i, desired in enumerate(expected):
        desc, packed = blocks[i // 16]
        width = desc % 16
        offset = i % 16
        before = sum(field(desc, 4 + j * width, width) for j in range(offset))
        length = field(desc, 4 + offset * width, width)
        if field(packed, before, length) != desired:
            raise ValueError(f"retained row differs at {i}")
    return expected, blocks, total, payload.bit_length()


def direct_table(blocks):
    render = lambda pair: "(" + ", ".join(map(constant, pair)) + ")"
    return "private def rowBlock (i : ℕ) : ℕ × ℕ :=\n" + lookup(blocks, render, (0, 0), 2) + "\n\n"


def benchmark(source, packed, expected, plan, folder):
    folder.mkdir(parents=True, exist_ok=True)
    first = source.index("private def blockLengthData")
    end = source.index("private def baseData", first)
    decoding = source[source.index("def finiteRowWord "):source.index("\nstructure DecodedGraph")].strip()
    keep = source[source.index("private def survivor "):source.index("\nprivate def reversal ")].strip()
    header = "import Init\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace W402BlockBench\n\n"
    old = "namespace Original\n" + source[first:end] + "end Original\n\n"
    new = "namespace Reduced\n" + packed + "end Reduced\n\n"
    ew = "def expectedWord (i : Nat) : Nat :=\n" + lookup(expected, constant, 0, 2) + "\n"
    body = (header + decoding + "\n\n" + keep + "\n\n" + old + new + ew
            + "def agreesAtRow (block : Nat → Nat × Nat) (i : Nat) : Bool :=\n"
            + "  if survivor i then finiteRowWord (block (i / 16)) (i % 16) == expectedWord i else true\n"
            + "end W402BlockBench\n")
    data = body.replace("ℕ", "Nat").replace("private def", "def")
    (folder / "BlockData.lean").write_text(data, encoding="utf-8")
    for label in ("Original", "Reduced"):
        out = ("import BlockData\n\nnamespace W402BlockBench\n\nset_option maxRecDepth 100000 in\n"
               "set_option maxHeartbeats 0 in\n" + f"theorem checked{label} :\n"
               + f"    (List.range {plan['source_rows']}).all (agreesAtRow {label}.rowBlock) = true := by\n"
               + "  decide +kernel\n\n" + f"#print axioms checked{label}\nend W402BlockBench\n")
        (folder / (label + "Lookup.lean")).write_text(out, encoding="utf-8")


def run(worker, output=None):
    result = []
    for distance in range(2, 7):
        file = (f"checker/near-reversals/distance-{distance}.json" if distance < 6
                else "checker/distance-six-reversed-copies.json")
        plan = json.loads((worker / file).read_bytes())
        if distance < 6:
            raw = (worker / "corrected-packet" / plan["target"]).read_bytes()
            checksum = plan["sha256"]
        else:
            row, = json.loads((worker / "checker/reversed-six-clean.json").read_bytes())["targets"]
            raw = (worker / row["source"]).read_bytes()
            checksum = row["sha256"]
        if hashlib.sha256(raw).hexdigest() != checksum:
            raise ValueError("original graph source differs")
        source = raw.decode()
        expected, blocks, bits, original_bits = rows(source, plan)
        table = direct_table(blocks)
        first = source.index("private def blockLengthData")
        end = source.index("private def baseData", first)
        updated = source[:first] + table + source[end:]
        item = {"distance":distance, "groups":len(blocks), "active_words":plan["ordinary_rows"] + plan["reversed_copies"],
                "stored_payload_bits":bits, "original_payload_bits":original_bits,
                "original_table_bytes":len(source[first:end].encode()), "table_bytes":len(table.encode()),
                "original_source_bytes":len(raw), "source_bytes":len(updated.encode())}
        result.append(item)
        if distance == 6 and hashlib.sha256(updated.encode()).hexdigest() != "1f3d2a158337be1a8c928a6e2128ab432788847c549e1f94344b7c872b6411a8":
            raise ValueError("the reduced registered source differs from its independent replay")
        if distance == 6 and output:
            output.mkdir(parents=True, exist_ok=True)
            (output / Path(plan["target"]).name).write_bytes(updated.encode())
            benchmark(source, table, expected, plan, output)
    frozen = json.loads((worker / "checker/retained-block-sizes.json").read_bytes())
    if result != frozen:
        raise ValueError("table lengths differ from the independent row-by-row replay")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("worker", type=Path)
    cli.add_argument("--output", type=Path)
    args = cli.parse_args()
    print(json.dumps(run(args.worker.resolve(), args.output), indent=2))
