"""Compile row covers once and verify original arithmetic progression cases with the stock kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "unit"))
from render import geometry
from check_full22 import configure, package
from check_domains import ARCHIVE_SHA256, ORIGINAL
from replay_duals import verify

NS = "Erdos142Interval90.UnitCover.LayeredPacking"
FLAGS = ["open FourTermInterval FourTermInterval.Extrema", "set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_module(build, name, imports, lines, namespace=NS):
    source = ["import " + module for module in imports] + ["", "namespace " + namespace, *FLAGS, ""]
    (build / (name + ".lean")).write_text("\n".join(source + lines + ["", "end " + namespace, ""]),
                                          encoding="utf-8", newline="\n")


def checked_base(build, stock):
    archive = HERE / "full22/original-compressed21.zip"
    assert digest(archive) == ARCHIVE_SHA256
    with zipfile.ZipFile(archive) as zipped:
        receipt = json.loads(zipped.read("build/compressed21-kernel.json"))
        assert receipt["worker"] == ORIGINAL and receipt["exit_status"] == 0
        for name, expected in receipt["sources"].items():
            assert name == Path(name).name and name.endswith(".lean")
            data = zipped.read("build/" + name)
            assert hashlib.sha256(data).hexdigest() == expected
            (build / name).write_bytes(data)
    for path in (HERE.parent/"unit/UnitCover.lean", HERE/"PhysicalTree.lean", HERE/"LayeredPacking.lean"):
        shutil.copyfile(path, build / path.name)
    written = set()

    def restore(name):
        if name == "Std" or name in written:
            return
        for dep in stock.imports(build / (name + ".lean")):
            restore(dep)
        stock.kernel(build, name)
        written.add(name)

    restore("LayeredPacking")
    return sorted(written)


def prepare_rows(build, stock, indices):
    rows = geometry()
    lookup, pages = {}, []
    for page, start in enumerate(range(0, len(indices), 36)):
        name = f"LayerRows{page:03}"
        pages.append(name)
        lines = []
        for index in indices[start:start+36]:
            a, d, width, cap, bits = rows[index]
            label = f"siteRow{index}"
            lines.append(f"def {label} : Cell := fromWindow ⟨{a},{d},{width},{cap},1⟩ {bits} " +
                         "(by decide +kernel) (by decide +kernel)")
            lookup[index] = name
        write_module(build, name, ["LayeredPacking"], lines)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda name: stock.kernel(build, name), pages))
    return lookup


def planes(ids, rows):
    mask, charge = 0, 0
    layers = []
    for index in reversed(ids):
        row = rows[index]
        carry = row[4]
        mask |= carry
        charge += row[3]
        i = 0
        while carry:
            if i == len(layers):
                layers.append(0)
            previous = layers[i]
            layers[i] ^= carry
            carry &= previous
            i += 1
    return mask, charge, layers


def source_group(build, name, records, geometry_rows, imports, stock):
    lines, cache, nodes, pages, pairs = [], {}, {}, set(), []
    stat = {"leaves": 0, "splits": 0, "cell_counts": 0, "plane_counts": 0, "conflicts": 0}

    def emit(tree):
        if tree[0] == "s":
            _, site, selected, rejected = tree
            assert 0 <= site < 45
            left, right = emit(selected), emit(rejected)
            key = (site,left,right)
            stat["splits"] += 1
            if key not in nodes:
                label = f"fork{len(nodes)}"
                lines.append(f"private def {label} : Tree := .split {45+site} {left} {right}")
                nodes[key] = label
            return nodes[key]
        tag, denominator, raw = tree
        assert tag == "l" and denominator in (0,1)
        ids = tuple(sorted(raw))
        pages.update(imports[index] for index in ids)
        key = (denominator,ids)
        stat["leaves"] += 1
        if denominator == 0:
            assert len(ids) == 1
            stat["conflicts"] += 1
        else:
            mask, charge, layers = planes(ids, geometry_rows)
            stat["cell_counts"] += len(ids)
            stat["plane_counts"] += len(layers)
        if key not in cache:
            label = f"leaf{len(cache)}"
            if denominator == 0:
                lines.append(f"private def {label} : Tree := .conflict siteRow{ids[0]}")
            else:
                terms = ", ".join(f"siteRow{i}" for i in ids)
                lines.extend([f"private def {label} : Tree := .packing",
                              f"  ⟨[{terms}], {mask}, {charge}, {layers}, by decide +kernel⟩"])
            cache[key] = label
        return cache[key]

    block = NS + "." + name
    for word, tree in records:
        pairs.append(f"({word}, {emit(tree)})")
    lines += ["private def records : List (Nat × Tree) := [" + ", ".join(pairs) + "]",
              "def words : List Nat := records.map Prod.fst",
              "theorem all : BoundFor words := LayeredPacking.family (by decide +kernel : checks records = true)"]
    write_module(build, name, sorted(pages), lines, block)
    stock.kernel(build, name)
    return name, stat


def all_indices(tree):
    if tree[0] == "s":
        yield from all_indices(tree[2])
        yield from all_indices(tree[3])
    else:
        yield from tree[2]


def compose(build, groups, stock):
    def balanced(xs, words):
        if len(xs) == 1:
            return xs[0] + (".words" if words else ".all")
        mid = len(xs)//2
        a, b = balanced(xs[:mid], words), balanced(xs[mid:], words)
        return f"({a} ++ {b})" if words else f"(join_families {a} {b})"
    root = "LayeredOriginal21"
    lines = ["def words : List Nat := " + balanced(groups, True),
             "theorem all : BoundFor words := " + balanced(groups, False)]
    write_module(build, root, groups, lines, NS+"."+root)
    stock.kernel(build, root)
    return root


def sources(mode):
    if mode == "examples":
        records = [json.loads(line) for line in (HERE.parent/"unit/examples.jsonl").read_bytes().splitlines()]
        assert len(records) == 4
        return records
    directory = HERE.parent/"erasures/spread21"
    receipt = json.loads((directory/"receipt.json").read_bytes())
    original = gzip.decompress((directory/"physical-trees.jsonl.gz").read_bytes())
    assert hashlib.sha256(original).hexdigest() == receipt["trace_sha256"]
    words = (directory/"source-masks.txt").read_bytes()
    assert hashlib.sha256(words).hexdigest() == receipt["words_sha256"]
    records = [json.loads(line) for line in original.splitlines()]
    assert [x for x,_ in records] == list(map(int,words.splitlines())) and len(records) == 1011
    return records


def run(mode, build, exe):
    build.mkdir(parents=True, exist_ok=True)
    stock, compiler = configure(exe)
    checked_base(build, stock)
    records = sources(mode)
    independently = verify(records, population=21)
    indices = sorted({i for _,tree in records for i in all_indices(tree)})
    imports = prepare_rows(build, stock, indices)
    geometry_rows = geometry()
    groups = [(f"LayerOrig{offset//12:04}",records[offset:offset+12]) for offset in range(0,len(records),12)]
    def compile_group(entry):
        name, subset = entry
        row = source_group(build, name, subset, geometry_rows, imports, stock)
        print(json.dumps({"ordinary_kernel_module":name,"profiles":len(subset)}), flush=True)
        return row
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(compile_group,groups))
    total = {key: sum(counts[key] for _,counts in results) for key in results[0][1]}
    assert total["leaves"] == independently["leaves"]
    assert total["splits"] + total["leaves"] == independently["nodes"]
    if mode == "examples":
        assert (total["cell_counts"],total["plane_counts"],total["leaves"]) == (340,51,17)
    root = compose(build,[name for name,_ in results],stock)
    targets = [("LayeredPacking",NS+"."+n) for n in ("add_credit","planes_credit","Packing.sound","Tree.sound","family")]
    targets.append((root,NS+"."+root+".all"))
    receipt = {"worker": os.environ["GITHUB_SHA"], "run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
               "mode":mode,"totals":total,"independent":independently,"axioms":stock.audit(build,"AuditLayered"+mode,targets),
               "exit_status":0, "sources":{p.name:digest(p) for p in sorted(build.glob("*.lean"))}}
    (build/"layered-kernel.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k!="sources"}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("examples","original"))
    parser.add_argument("build", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    run(args.mode,args.build.resolve(),args.lean.resolve())
