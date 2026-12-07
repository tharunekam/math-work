"""Emit finite Lean routing theorems for one genuine ZDD subtree or the full forest."""
import argparse
from array import array
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
ZDD = HERE.parent
NAMESPACE = "FourTermInterval.LeftZdd"


def checked(path, record, binary=False):
    data = path.read_bytes()
    if not binary:
        data = b64decode(data.strip(), validate=True)
    size = record.get("byte_length", record.get("bytes"))
    if len(data) != size or sha256(data).hexdigest() != record["sha256"]:
        raise ValueError(f"size or SHA-256 mismatch: {path}")
    return data


def zdd():
    manifest = json.loads((ZDD / "manifest.json").read_bytes())
    raw = b"".join(checked(ZDD / p["file"], p, binary=True) for p in manifest["parts"])
    low, high = array("I", [0, 0]), array("I", [0, 0])
    bits = bytearray(2)
    count, must = array("I", [0, 1]), array("Q", [0, 0])
    for layer in manifest["levels"]:
        start, size = layer["offset"], layer["bytes"]
        data = raw[start:start + size]
        assert sha256(data).hexdigest() == layer["sha256"]
        pos = 0

        def nat():
            nonlocal pos
            value = shift = 0
            while True:
                digit = data[pos]
                pos += 1
                value |= (digit & 127) << shift
                if digit < 128:
                    return value
                shift += 7
                assert shift < 28

        bit = layer["bit"]
        for _ in range(layer["nodes"]):
            a, b = nat(), nat()
            assert a < len(low) and 0 < b < len(low)
            low.append(a)
            high.append(b)
            bits.append(bit)
            count.append(count[a] + count[b])
            upper = (1 << bit) | must[b]
            must.append(upper & must[a] if a else upper)
        assert pos == len(data)
    assert len(low) == manifest["root"] + 1 and count[-1] == 8281508
    return low, high, bits, count, must


class Forest:
    def __init__(self, tree):
        self.low, self.high, self.bits, self.count, self.must = tree
        self.root = len(self.low) - 1
        size = self.count[-1]
        self.stop = array("I", [0]) * size
        self.kind = bytearray(size)
        self.ranges = []
        self.target = None
        self.target_cut = None
        self.seed_override = {}

    def children(self, node):
        fuel, i, base, start = node
        assert fuel and i > 1
        a, b = self.low[i], self.high[i]
        return ((fuel-1, a, base, start),
                (fuel-1, b, base + (1 << self.bits[i]), start + self.count[a]))

    def decode(self, record):
        row = json.loads(record.read_bytes())
        lo, hi = row["lo"], row["hi"]
        data = checked(record.with_suffix(".b64"), row)
        n = visits = banks = closes = close_words = 0

        def walk(node):
            nonlocal n, visits, banks, closes, close_words
            _, i, base, a = node
            b = a + self.count[i]
            if not i or b <= lo or a >= hi:
                return
            tag = (data[n//4] >> (2*(n%4))) & 3
            n += 1
            if tag == 2:
                for child in self.children(node):
                    walk(child)
                return
            assert tag < 2 and lo <= a < b <= hi and self.stop[a] == 0
            self.stop[a], self.kind[a] = b, tag
            if self.target is not None and a <= self.target[0] < self.target[1] <= b:
                self.target_cut = (tag, base + self.must[i])
            visits += b-a
            if tag == 0:
                banks += b-a
            else:
                closes += 1
                close_words += b-a

        walk((45, self.root, 0, 0))
        assert n == row["nodes"] and len(data) == (n+3)//4
        assert not n%4 or (data[-1] >> (2*(n%4))) == 0
        assert visits == row["visitedWords"] == hi-lo
        assert (banks, closes, close_words) == tuple(row["counts"][k] for k in ("bank", "closed", "closed_words"))
        self.ranges.append((lo, hi))

    def select(self, ordinal, limit):
        node = (45, self.root, 0, 0)
        while self.count[node[1]] > limit:
            left, right = self.children(node)
            node = left if ordinal < right[3] else right
        return node

    def subplan(self, node):
        _, i, base, pos = node
        if i == 0:
            return ".empty"
        if self.stop[pos] == pos + self.count[i]:
            if self.kind[pos] == 0:
                return ".bank"
            return f"(.cut {self.seed_override.get(pos, base + self.must[i])})"
        if i == 1:
            raise ValueError(f"uncovered physical ordinal {pos}")
        a, b = self.children(node)
        return f"(.split {self.subplan(a)} {self.subplan(b)})"


def module(out, name, imports, lines):
    text = [*("import " + x for x in dict.fromkeys(imports)), "", f"namespace {NAMESPACE}",
            "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", *lines,
            f"end {NAMESPACE}", ""]
    (out / (name + ".lean")).write_text("\n".join(text), encoding="utf8")
    return name


def emit(forest, out, start, block, page, numeric, rows=False):
    capmod = "Numeric23Results" if numeric else "ExactWidth23"
    cap = "FourTermInterval.MaskCapacity.Width23." + ("numeric_upper" if numeric else "upper")
    emitted = []
    sound = "row_plan_sound" if rows else "plan_sound"
    core = "MixedRowPlan" if rows else "MixedPlan"
    def name(node):
        f, i, b, _ = node
        return f"physical_{f}_{i}_{b}"

    def part(node):
        return f"PhysicalClaim {node[0]} {node[1]} {node[2]}"

    def visit(node):
        lines = []
        def body(n):
            f, i, b, p = n
            term = name(n)
            if not i:
                return f"(claim_empty {f} {b})"
            size = forest.count[i]
            if size <= block or forest.stop[p] == p+size:
                expr = forest.subplan(n)
                lines.append(f"theorem {term} : {part(n)} :=\n  {sound} {cap} {expr} {f} {i} {b} (by decide +kernel)")
            else:
                a, c = forest.children(n)
                x, y = body(a), body(c)
                lines.append(f"theorem {term} : {part(n)} :=\n  claim_join (by decide) {x} {y}")
            return term

        module_name = "MixedRoute" + name(node)[8:]
        if forest.count[node[1]] <= page or forest.stop[node[3]] == node[3]+forest.count[node[1]]:
            body(node)
            imports = [core, capmod]
        else:
            imports = ["MixedPlan"]
            args = []
            for child in forest.children(node):
                if child[1]:
                    source, theorem = visit(child)
                    imports.append(source)
                    args.append(theorem)
                else:
                    args.append(f"(claim_empty {child[0]} {child[2]})")
            lines.append(f"theorem {name(node)} : {part(node)} :=\n  claim_join (by decide) {' '.join(args)}")
        emitted.append(module(out, module_name, imports, lines))
        return module_name, name(node)

    last, theorem = visit(start)
    final = "MixedRouteComplete" if start == (45, forest.root, 0, 0) else "MixedPilot" + name(start)[8:]
    exported = "all_physical_routed" if final == "MixedRouteComplete" else "pilot_" + name(start)
    emitted.append(module(out, final, [last], [f"theorem {exported} : {part(start)} := {theorem}",
                                               f"#print axioms {exported}"]))
    return emitted


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--ordinal", type=int, default=9)
    p.add_argument("--size", type=int, default=8)
    p.add_argument("--full", action="store_true")
    p.add_argument("--numeric", action="store_true")
    p.add_argument("--rows", action="store_true")
    p.add_argument("--block", type=int, default=8)
    p.add_argument("--page", type=int, default=4096)
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    fr = Forest(zdd())
    total = fr.count[-1]
    assert 1 <= args.block <= args.page and 0 <= args.ordinal < total and args.size > 0
    start = (45, fr.root, 0, 0) if args.full else fr.select(args.ordinal, args.size)
    a, b = start[3], start[3] + fr.count[start[1]]
    fr.target = (a, b)
    for x in range((a//65536)*65536, b, 65536):
        fr.decode(HERE / "output" / f"{x:07}.json")
    if fr.target_cut is not None:
        tag, seed = fr.target_cut
        fr.stop[a], fr.kind[a] = b, tag
        fr.seed_override[a] = seed
    if args.full:
        assert fr.ranges == [(x, min(x+65536, total)) for x in range(0, total, 65536)]
    source_files = [("MixedPlan.lean", HERE), ("MixedZddRoute.lean", ZDD)]
    if args.rows:
        source_files.append(("MixedRowPlan.lean", HERE))
    for filename, where in source_files:
        source = where / filename
        if source.resolve() != (args.out / filename).resolve():
            shutil.copyfile(source, args.out / filename)
    prerequisites = ["MixedZddRoute", "MixedPlan"] + (["MixedRowPlan"] if args.rows else [])
    for m in [*prerequisites, *emit(fr, args.out, start, args.block, args.page, args.numeric, args.rows)]:
        print(m)


if __name__ == "__main__":
    main()
