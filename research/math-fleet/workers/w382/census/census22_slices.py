"""Independently generate, kernel-check and compose every ten-bit slice of the 45-site census."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import time

from census22_base import OPTIONS, pack, unpack, write_source
from native_project import configure

HERE = Path(__file__).resolve().parent
NS = "FourTermInterval.Population22Partition"
DATA = "FourTermInterval.Capped.Full22Data"
OPEN = ["open FourTermInterval FourTermInterval.Extrema", "open " + NS, "open " + DATA]
DIGEST = "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"


def source_request(build, executable, base):
    stock, version, _ = configure(build, build, executable)
    unpack(base / "census22-base.tar.gz", build)
    record = json.loads((build / "population22-base.json").read_bytes())
    assert record["worker"] == os.environ["GITHUB_SHA"] and record["compiler"] == version
    assert record["exit_status"] == 0
    return stock, version


def read_inputs():
    plan = json.loads((HERE / "population22-frontier.json").read_bytes())
    caps = json.loads((HERE / "maxima-through-45.json").read_bytes())["caps"]
    raw = (HERE / "population22.u64le").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST and len(raw) == 265779 * 8
    buckets = [[] for _ in range(1024)]
    last = -1
    for word, in struct.iter_unpack("<Q", raw):
        assert last < word < 2**45 and word.bit_count() == 22
        buckets[word % 1024].append(word)
        last = word
    assert plan["catalogue_sha256"] == DIGEST and len(plan["classes"]) == 1024
    assert all(row["key"] == i and row["profiles"] == len(buckets[i]) for i, row in enumerate(plan["classes"]))
    return plan, buckets, caps


def geometry(key, caps, expected, budget):
    rows = [[] for _ in range(45)]
    for third in range(45):
        for step in range(1, min(third//2, 44-third)+1):
            required = (1 << (third-2*step)) | (1 << (third-step)) | (1 << third)
            rows[third].append((required, 1 << (third+step)))

    def propagate(past, banned, point):
        for required, excluded in rows[point]:
            if past & required == required:
                banned |= excluded
        return banned

    banned = 0
    for point in range(10):
        banned = propagate(key, banned, point)
    state = (10, key, banned, 22-key.bit_count())
    seen = set()

    def visit(current):
        point, past, banned, needed = current
        if needed == 0:
            assert past in expected and past not in seen
            seen.add(past)
            return 1, None
        if point == 45 or caps[45-point] < needed:
            return 1, None
        off = (point+1, past, banned, needed)
        left_size, left_tree = visit(off)
        children = [(off, left_size, left_tree)]
        if not banned & (1 << point):
            next_past = past | (1 << point)
            on = (point+1, next_past, propagate(next_past, banned, point), needed-1)
            right_size, right_tree = visit(on)
            children.append((on, right_size, right_tree))
        size = 1 + sum(x[1] for x in children)
        return size, children if size > budget else None

    count, tree = visit(state)
    assert seen == expected
    return state, count, tree


def bst_source(lines, seq):
    serial = 0
    def build(words):
        nonlocal serial
        if not words:
            return ".empty"
        middle = len(words)//2
        lo, hi = build(words[:middle]), build(words[middle+1:])
        expr = f"(.node {lo} {words[middle]} {hi})"
        if len(words) < 32:
            return expr
        name = f"treePart{serial:04}"
        serial += 1
        lines.append(f"private def {name} : ForwardCatalogue.MaskSet := {expr}")
        return name
    root = build(seq)
    lines.append(f"def catalogue : ForwardCatalogue.MaskSet := {root}")
    lines.append("def words : List Nat := catalogue.words")


def check_class(stock, build, row, words, caps, budget):
    started = time.monotonic()
    key = row["key"]
    stem = f"Pop22Key{key:04}"
    namespace = NS + "." + stem
    def save(name, lines):
        write_source(build, name, lines)
        stock.kernel(build, name)
    def header(imports):
        return [f"import {name}" for name in imports] + ["", f"namespace {namespace}", *OPEN, *OPTIONS, ""]
    if row.get("obstruction") is not None:
        a, d = row["obstruction"]
        assert not words and 0 < d and a+3*d < 10 and all(key & (1 << (a+i*d)) for i in range(4))
        lines = header(["Population22Data"])
        lines += [f"def result : Slice {key} {key+1} 0 :=",
                  f"  ⟨[], obstructed {key} {a} {d} (by decide) (by decide) (by decide +kernel), rfl, rfl⟩",
                  f"end {namespace}"]
        save(stem, lines)
        return {"key": key, "profiles": 0, "nodes": 0, "ground": 0, "exit_status": 0}

    initial, nodes, tree = geometry(key, caps, set(words), budget)
    assert initial[2] == row["initial_banned"] and nodes == row["nodes"]
    data = stem + "Data"
    lines = header(["Population22Data"])
    bst_source(lines, words)
    lines += [f"theorem word_count : words.length = {len(words)} := by decide +kernel",
              "theorem word_valid : words.all goodWord = true := by decide +kernel", f"end {namespace}"]
    save(data, lines)
    leaves = []
    joins = []

    def statement(s):
        point, prior, banned, needed = s
        return (f"ForwardCatalogue.classify fastCap (fun w => catalogue.contains w) rows "
                f"{45-point} {point} {prior} {banned} {prior} {needed} = true")

    def compose(state, children):
        if children is None:
            number = len(leaves)
            leaves.append((state, f"ground{number:05}"))
            return leaves[-1][1]
        labels = [compose(child, sub) for child, _, sub in children]
        point, prior, banned, needed = state
        args = (f"(cap := fastCap) (accept := fun w => catalogue.contains w) (table := rows) "
                f"(left := {44-point}) (point := {point}) (prior := {prior}) "
                f"(banned := {banned}) (code := {prior}) (need := {needed-1})")
        if len(labels) == 1:
            assert banned & (1 << point)
            proof = f"ForwardCatalogue.classify_blocked {args} (by decide +kernel) {labels[0]}"
        else:
            proof = f"ForwardCatalogue.classify_split {args} {labels[0]} {labels[1]}"
        name = f"branch{len(joins):05}"
        joins.append((name, statement(state), proof))
        return name

    root = compose(initial, tree)
    assert len(leaves) == row["units"]
    modules = []
    for start in range(0, len(leaves), 12):
        name = f"{stem}Chunk{start//12:04}"
        lines = header([data])
        for state, label in leaves[start:start+12]:
            lines += [f"theorem {label} : {statement(state)} := by decide +kernel", ""]
        lines.append(f"end {namespace}")
        write_source(build, name, lines)
        modules.append(name)
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda name: stock.kernel(build, name), modules))
    lines = header(modules)
    for name, typ, proof in joins:
        lines += [f"private theorem {name} : {typ} :=", "  " + proof, ""]
    lines += [f"theorem covered : Cover {key} {key+1} words := by",
              "  apply singleton", "  intro selection free initial size",
              "  change mask selection 0 45 ∈ catalogue.words",
              f"  apply PrefixCatalogue.covers (remaining := 35) (needed := {initial[3]})",
              "    Capped.ForwardCap44.all rows catalogue (by decide) (by decide) (by decide +kernel)",
              "    ?_ free initial size", "  rw [← funext fastCap_eq]",
              f"  have banned : PrefixCatalogue.bans rows {key} 10 = {initial[2]} := by decide +kernel",
              "  rw [banned]", f"  exact {root}", "",
              f"def result : Slice {key} {key+1} {len(words)} := ⟨words, covered, word_valid, word_count⟩",
              f"end {namespace}"]
    save(stem, lines)
    return {"key": key, "profiles": len(words), "nodes": nodes, "ground": len(leaves),
            "compiler_modules": len(modules) + 2, "seconds": time.monotonic()-started, "exit_status": 0}


def join_source(name, children, first, stop, size):
    def balanced(items):
        if len(items) == 1:
            return items[0]
        middle = len(items)//2
        return f"(Slice.append {balanced(items[:middle])} {balanced(items[middle:])})"
    return [f"import {child}" for child in children] + [
        "", f"namespace {NS}.{name}", *OPEN, *OPTIONS,
        f"def result : Slice {first} {stop} {size} := " + balanced([x+".result" for x in children]),
        f"end {NS}.{name}", ""]


def publish_checked(archive, record, mode):
    # The original population-22 publisher stores checked ranges on this worker's
    # branch using a fresh parent, a non-force ref update and immutable readback.
    sys.path.insert(0, str(HERE.parent / "forest"))
    from publication import publish_verified
    destination = archive.parent / "durable"
    destination.mkdir(exist_ok=True)
    stem = f"census22-{os.environ['GITHUB_RUN_ID']}-{mode}"
    files = []
    with archive.open("rb") as source:
        while data := source.read(24*1024*1024):
            path = destination / f"{stem}.{len(files):03}"
            path.write_bytes(data)
            files.append(path)
    summary = {"archive": archive.name, "bytes": archive.stat().st_size,
               "sha256": archive.with_suffix(".sha256").read_text().strip(),
               "chunks": [{"name": p.name, "bytes": p.stat().st_size,
                           "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in files],
               "receipt": record}
    manifest = destination / (stem + ".json")
    manifest.write_text(json.dumps(summary, indent=2) + "\n")
    commit = publish_verified([*files, manifest],
        f"W382 Erdos142: preserve verified population22 {mode}; 0 sorry in checked sources", destination)
    if commit is not None:
        print(json.dumps({"durable_commit": commit, "manifest": manifest.name}), flush=True)


def run(mode, build, executable, base, output, index=0):
    stock, version = source_request(build, executable, base)
    plan, buckets, caps = read_inputs()
    if mode == "pilot":
        keys = plan["pilot_keys"]
    elif mode == "part":
        first, stop = plan["ranges"][index]
        keys = list(range(first, stop))
    else:
        raise ValueError(mode)
    records = []
    for k in keys:
        record = check_class(stock, build, plan["classes"][k], buckets[k], caps, plan["budget"])
        records.append(record)
        print(json.dumps(record), flush=True)
    modules = [f"Pop22Key{k:04}" for k in keys]
    profiles = sum(r["profiles"] for r in records)
    if mode == "part":
        name = f"Pop22Range{index:02}"
        write_source(build, name, join_source(name, modules, first, stop, profiles))
        stock.kernel(build, name)
        exports = [(name, f"{NS}.{name}.result")]
    else:
        exports = [(name, f"{NS}.{name}.result") for name in modules]
    receipt = {"worker": os.environ["GITHUB_SHA"], "compiler": version,
               "registered_run": os.environ["GITHUB_RUN_ID"], "mode": mode, "index": index,
               "profiles": profiles, "records": records, "exit_status": 0,
               "axioms": stock.audit(build, "AuditPopulation22Part", exports)}
    output.mkdir(exist_ok=True, parents=True)
    stem = f"part-{index:02}" if mode == "part" else "pilot"
    receipt_path = build / ("census22-" + stem + ".json")
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    files = [p for p in build.glob("Pop22*") if p.suffix in (".lean", ".olean", ".log", ".command")]
    archive = output / ("census22-" + stem + ".tar.gz")
    pack(archive, files + [receipt_path])
    publish_checked(archive, receipt, stem)
    print(json.dumps({k:v for k,v in receipt.items() if k != "records"}), flush=True)


def join(build, executable, base, output, archives):
    stock, version = source_request(build, executable, base)
    plan, _, _ = read_inputs()
    modules, receipts = [], []
    for index, (first, stop) in enumerate(plan["ranges"]):
        unpack(archives / f"census22-part-{index:02}.tar.gz", build)
        receipt = json.loads((build / f"census22-part-{index:02}.json").read_bytes())
        assert receipt["worker"] == os.environ["GITHUB_SHA"] and receipt["compiler"] == version
        assert receipt["registered_run"] == os.environ["GITHUB_RUN_ID"] and receipt["exit_status"] == 0
        assert [row["key"] for row in receipt["records"]] == list(range(first, stop))
        assert receipt["profiles"] == sum(plan["classes"][k]["profiles"] for k in range(first, stop))
        receipts.append(receipt)
        modules.append(f"Pop22Range{index:02}")
    total = sum(r["profiles"] for r in receipts)
    assert total == 265779 and plan["ranges"][0][0] == 0 and plan["ranges"][-1][1] == 1024
    assert all(a[1] == b[0] for a,b in zip(plan["ranges"], plan["ranges"][1:]))
    root = "Pop22Complete"
    lines = join_source(root, modules, 0, 1024, total)[:-2]
    lines += ["def words : List Nat := result.words",
              "theorem length_eq : words.length = 265779 := result.length_eq",
              "theorem exact_membership (word : Nat) : word ∈ words ↔",
              "    ∃ selection : Nat → Bool, Free selection 45 ∧ count selection 0 45 = 22 ∧",
              "      mask selection 0 45 = word := by",
              "  constructor",
              "  · intro member",
              "    obtain ⟨free, size, eq⟩ := goodWord_sound (List.all_eq_true.mp result.valid word member)",
              "    exact ⟨word.testBit, free, size, eq⟩",
              "  · rintro ⟨selection, free, size, rfl⟩",
              "    exact complete result.cover selection free size", f"end {NS}.{root}", ""]
    write_source(build, root, lines)
    stock.kernel(build, root)
    audit = stock.audit(build, "AuditEveryPopulation22",
                       [(root, f"{NS}.{root}.{name}") for name in ("length_eq", "exact_membership")])
    output.mkdir(exist_ok=True, parents=True)
    report = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
              "compiler": version, "width": 45, "population": 22, "profiles": total,
              "all_1024_prefixes": True, "ranges": plan["ranges"], "catalogue_sha256": DIGEST,
              "axioms": audit, "exit_status": 0, "physical_90_upper_bound": False}
    (build / "full-population22.json").write_text(json.dumps(report, indent=2) + "\n")
    archive = output / "census22-complete.tar.gz"
    pack(archive, [p for p in build.iterdir()
         if p.suffix in (".lean", ".olean", ".json", ".jsonl", ".command", ".log")])
    publish_checked(archive, report, "complete")
    print(json.dumps(report), flush=True)

if __name__ == "__main__":
    mode = sys.argv[1]
    arguments = [Path(x).resolve() for x in sys.argv[2:6]]
    if mode == "join":
        join(*arguments, Path(sys.argv[6]).resolve())
    elif mode in ("part", "pilot"):
        run(mode, *arguments, int(sys.argv[6]) if len(sys.argv) > 6 else 0)
    else:
        raise ValueError(mode)
