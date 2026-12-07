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


def emit(forest, out, start, block, page, numeric, rows=False, fast=False, wrap=True):
    capmod = "Numeric23Results" if numeric else "ExactWidth23"
    cap = "FourTermInterval.MaskCapacity.Width23." + ("numeric_upper" if numeric else "upper")
    emitted = []
    sound = "fast_plan_sound" if fast else ("row_plan_sound" if rows else "plan_sound")
    core = "MixedFastPlan" if fast else ("MixedRowPlan" if rows else "MixedPlan")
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
    if not wrap:
        return emitted
    final = "MixedRouteComplete" if start == (45, forest.root, 0, 0) else "MixedPilot" + name(start)[8:]
    exported = "all_physical_routed" if final == "MixedRouteComplete" else "pilot_" + name(start)
    emitted.append(module(out, final, [last], [f"theorem {exported} : {part(start)} := {theorem}",
                                               f"#print axioms {exported}"]))
    return emitted


def partition(forest):
    groups = [[] for _ in range((forest.count[-1] + 65535)//65536)]

    def split(node):
        _, i, _, a = node
        if not i:
            return
        b = a + forest.count[i]
        if a//65536 == (b-1)//65536:
            groups[a//65536].append(node)
        else:
            for child in forest.children(node):
                split(child)

    split((45, forest.root, 0, 0))
    for j, group in enumerate(groups):
        cursor = j*65536
        for node in group:
            assert node[3] == cursor
            cursor += forest.count[node[1]]
        assert cursor == min((j+1)*65536,forest.count[-1])
    return groups


def physical_name(node):
    return f"physical_{node[0]}_{node[1]}_{node[2]}"


def physical_type(node):
    return f"PhysicalClaim {node[0]} {node[1]} {node[2]}"


def range_modules(fr, out, bank, roots, block, page, numeric, rows, fast):
    generated, modules, types, names = [], [], [], []
    for node in roots:
        batch = emit(fr,out,node,block,page,numeric,rows,fast,wrap=False)
        generated.extend(batch)
        modules.append(batch[-1])
        types.append(physical_type(node))
        names.append(physical_name(node))
    name = f"MixedChunk{bank:03}"
    theorem = f"chunk{bank:03}"
    statement = " ∧ ".join([*types, "True"])
    proof = "⟨"+", ".join([*names,"True.intro"])+"⟩"
    generated.append(module(out,name,modules,[f"theorem {theorem} : {statement} := {proof}",f"#print axioms {theorem}"]))
    ledger = {"chunk":bank, "lo":65536*bank,"hi":min(65536*(bank+1),fr.count[-1]),
              "root_module":name,"theorem":theorem,"modules":generated,
              "subtrees":[{"fuel":f,"id":i,"base":b,"lo":a,"hi":a+fr.count[i],
                           "theorem":physical_name((f,i,b,a))} for f,i,b,a in roots]}
    (out/(name+".json")).write_text(json.dumps(ledger,separators=(",",":"))+"\n",encoding="utf8")
    return generated


def joined_module(fr,out,groups):
    lines = []
    def glue(node):
        f,i,b,a = node
        if not i:
            return f"(claim_empty {f} {b})"
        if a//65536 == (a+fr.count[i]-1)//65536:
            return physical_name(node)
        no, yes = fr.children(node)
        x, y = glue(no), glue(yes)
        joined = f"global_{f}_{i}_{b}"
        lines.append(f"private theorem {joined} : {physical_type(node)} := claim_join (by decide) {x} {y}")
        return joined

    theorem = glue((45,fr.root,0,0))
    lines.extend([f"theorem all_physical_routed : PhysicalClaim 45 {fr.root} 0 := {theorem}",
                  "#print axioms all_physical_routed"])
    return module(out,"MixedRouteComplete",[f"MixedChunk{j:03}" for j in range(len(groups))],lines)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    p.add_argument("--ordinal", type=int, default=9)
    p.add_argument("--size", type=int, default=8)
    scope = p.add_mutually_exclusive_group()
    scope.add_argument("--full", action="store_true")
    scope.add_argument("--range", dest="range_index", type=int, choices=range(127), metavar="0..126")
    scope.add_argument("--join", action="store_true")
    p.add_argument("--numeric", action="store_true")
    p.add_argument("--rows", action="store_true")
    p.add_argument("--fast", action="store_true", help="Use the independently certified unary footprint shortcut before the row guard.")
    p.add_argument("--block", type=int, default=8)
    p.add_argument("--page", type=int, default=4096)
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    fr = Forest(zdd())
    total = fr.count[-1]
    assert 1 <= args.block <= args.page and 0 <= args.ordinal < total and args.size > 0
    groups = partition(fr)
    if args.join:
        print(joined_module(fr,args.out,groups))
        return
    start = (45, fr.root, 0, 0) if args.full else fr.select(args.ordinal, args.size)
    a, b = start[3], start[3] + fr.count[start[1]]
    if args.range_index is not None:
        a, b = args.range_index*65536, min(total,(args.range_index+1)*65536)
    fr.target = (a, b) if args.range_index is None else None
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
    if args.range_index is None:
        work = emit(fr,args.out,start,args.block,args.page,args.numeric,args.rows,args.fast)
    else:
        work = range_modules(fr,args.out,args.range_index,groups[args.range_index],args.block,args.page,args.numeric,args.rows,args.fast)
    for m in [*prerequisites, *work]:
        print(m)


if __name__ == "__main__":
    main()
