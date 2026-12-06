"""Replay the physical rank test on each original catalogue word with ordinary Lean."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "census"))
from census22_slices import read_inputs
from native_project import configure

NS = "Erdos142Interval90.Boundary.Rank"
DATA = NS + ".Original22"
FLAGS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]


def joined(items, operator):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return f"({joined(items[:mid], operator)} {operator} {joined(items[mid:], operator)})"


def joined_checks(items):
    if not items:
        return "rfl"
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return f"(append_checks {joined_checks(items[:mid])} {joined_checks(items[mid:])})"


def inputs():
    plan = json.loads((HERE / "rank22.json").read_bytes())
    table = bytes.fromhex((HERE / "rank22.hex").read_text())
    assert len(table) == 2**len(plan["sites"])
    assert hashlib.sha256(table).hexdigest() == plan["rank_uint8_sha256"]
    assert len(set(plan["sites"])) == len(plan["sites"]) and all(0 <= j < 22 for j in plan["sites"])
    return plan, table


def prepare(compile_source, plan, table):
    sites = plan["sites"]
    width = len(sites)
    lines = ["def site : Nat → Nat"] + [f"  | {i} => {v}" for i, v in enumerate(sites)]
    lines += ["  | _ => 0", f"theorem inside : ∀ i < {width}, site i < 22 := by",
              "  intro i hi", "  match i with"]
    lines += [f"  | {i} => decide" for i in range(width)] + [f"  | i+{width} => omega"]
    planes = []
    for k in range(1, max(table) + 1):
        plane = f"level{k:02}"
        planes.append(plane)
        raw = bytearray(len(table) // 8)
        for j, value in enumerate(table):
            if value >= k:
                raw[j//8] |= 1 << (j % 8)
        lines += [f"def {plane} : Pages := .word {hex(int.from_bytes(raw, 'little'))}",
                  f"theorem {plane}_closed : Closed {plane}.packed {width} := by",
                  "  intro j hj", "  match j with"]
        lines += [f"  | {i} => decide +kernel" for i in range(width)] + [f"  | i+{width} => omega"]
    lines += ["def planes : List Pages := [" + ", ".join(planes) + "]",
              f"theorem closed : ∀ p ∈ planes, Closed p.packed {width} := by", "  intro p hp",
              "  simp only [planes, List.mem_cons, List.not_mem_nil, or_false] at hp",
              "  rcases hp with " + " | ".join("rfl" for _ in planes)]
    lines += [f"  · exact {p}_closed" for p in planes]
    lines += [f"def accepted := improves {width} site planes",
              "theorem no_pair {s : Nat → Bool} (free : Free s 90)",
              "    (left : accepted (mask s 0 45) = true)",
              "    (right : accepted (mask (reversed s) 0 45) = true) : False :=",
              "  Rank.exclude inside closed free left right"]
    lines += ["theorem append_checks {a b : List Nat} (l : a.all accepted = true) (r : b.all accepted = true) :",
              "    (a ++ b).all accepted = true := by rw [List.all_append, l, r]"]
    compile_source("Rank22Parameters", ["SparseBoundaryRank"], lines)


def check_key(key, words, compile_source):
    name = f"Rank22Key{key:04}"
    lines = [f"namespace Key{key:04}"]
    blocks = []
    for pos in range(0, len(words), 32):
        label = f"part{pos//32:03}"
        blocks.append(label)
        lines += [f"def {label} : List Nat := {words[pos:pos+32]}",
                  f"theorem {label}_ok : {label}.all accepted = true := by decide +kernel"]
    lines += ["def words : List Nat := " + (joined(blocks, "++") if blocks else "[]"),
              "theorem checked : words.all accepted = true := by"]
    lines.append("  exact " + joined_checks([b+"_ok" for b in blocks]))
    lines += [f"end Key{key:04}"]
    compile_source(name, ["Rank22Parameters"], lines)
    return name


def run(args):
    build = args.build.resolve()
    stock, version, restore = configure(build, args.prior.resolve(), args.compiler.resolve())
    plan, table = inputs()
    original, buckets, _ = read_inputs()
    assert original["catalogue_sha256"] == plan["catalogue_uint64le_sha256"]
    for module in ("TruthColumns", "TruthSelections"):
        shutil.copyfile(HERE.parent / "lean" / (module + ".lean"), build / (module + ".lean"))
    for module in ("BoundarySites", "BoundaryGeometry", "BoundaryComposition", "SparseBoundaryRank"):
        shutil.copyfile(HERE / (module + ".lean"), build / (module + ".lean"))


    def compile_source(module, imports, lines):
        header = ["import "+dep for dep in imports] + ["", "namespace "+DATA,
            "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Boundary "+NS, *FLAGS]
        (build / (module+".lean")).write_text("\n".join(header+lines+["end "+DATA, ""]),
                                               encoding="utf-8", newline="\n")
        stock.kernel(build, module)

    def fingerprints():
        keep = []
        for p in build.iterdir():
            if p.is_file() and p.suffix in (".lean", ".olean") and not p.name.startswith(("Rank22Key", "Rank22Range", "Rank22Pilot", "Rank22All", "AuditRank22")):
                keep.append(p)
        return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(keep)}

    if args.index is None and not args.join:
        restore("SparseBoundaryRank")
        prepare(compile_source, plan, table)
    else:
        base = json.loads((build / "Rank22Pilot.json").read_bytes())
        assert base["worker"] == os.environ["GITHUB_SHA"] and base["compiler"] == version
        assert base["run"] == os.environ["GITHUB_RUN_ID"] and base["exit_status"] == 0
        assert base["rank_sha256"] == plan["rank_uint8_sha256"] and base["base_files"] == fingerprints()

    if args.join:
        files = []
        keys = []
        for i in range(8):
            module = f"Rank22Range{i:02}"
            r = json.loads((build / (module+".json")).read_bytes())
            wanted = list(range(128*i,128*(i+1)))
            assert r["worker"] == base["worker"] and r["run"] == base["run"]
            assert r["compiler"] == version and r["exit_status"] == 0 and r["keys"] == wanted
            assert r["rank_sha256"] == base["rank_sha256"] and r["catalogue_sha256"] == base["catalogue_sha256"]
            assert r["profiles"] == sum(len(buckets[k]) for k in wanted)
            keys += wanted
            files.append(module)
        assert keys == list(range(1024))
        labels = [f"Range{i:02}" for i in range(8)]
        root = "Rank22All"
        lines = ["def words : List Nat := "+joined([x+".words" for x in labels], "++"),
                 "theorem checked : words.all accepted = true := " + joined_checks([x+".checked" for x in labels]),
                 "theorem no_matching_ends {s : Nat → Bool} (free : Free s 90)",
                 "    (left : mask s 0 45 ∈ words) (right : mask (reversed s) 0 45 ∈ words) : False :=",
                 "  no_pair free (List.all_eq_true.mp checked _ left) (List.all_eq_true.mp checked _ right)"]
        compile_source(root, files, lines)
        axioms = stock.audit(build,"AuditRank22All",[(root,DATA+"."+x) for x in ("checked","no_matching_ends")])
        receipt = {"worker":base["worker"],"run":base["run"],"compiler":version,"keys":len(keys),
                   "profiles":sum(map(len,buckets)),"rank_sha256":base["rank_sha256"],
                   "catalogue_sha256":base["catalogue_sha256"],"axioms":axioms,"exit_status":0}
        (build / "Rank22All.json").write_text(json.dumps(receipt,indent=2)+"\n")
        print(json.dumps(receipt),flush=True)
        return

    if args.index is None:
        keys = [3, 294, 341]
        label = "Pilot"
    else:
        assert 0 <= args.index < 8
        keys = list(range(128*args.index, 128*(args.index+1)))
        label = f"Range{args.index:02}"
    with ThreadPoolExecutor(max_workers=2) as pool:
        names = list(pool.map(lambda k: check_key(k, buckets[k], compile_source), keys))
    parts = [f"Key{i:04}.words" for i in keys]
    lines = ["namespace "+label, "def words : List Nat := "+joined(parts, "++"),
             "theorem checked : words.all accepted = true := " + joined_checks([f"Key{k:04}.checked" for k in keys]),
             "theorem no_matching_ends {s : Nat → Bool} (free : Free s 90)",
             "    (left : mask s 0 45 ∈ words) (right : mask (reversed s) 0 45 ∈ words) : False :=",
             "  no_pair free (List.all_eq_true.mp checked _ left) (List.all_eq_true.mp checked _ right)",
             "end "+label]
    root = "Rank22"+label
    compile_source(root, names, lines)
    axioms = stock.audit(build, "Audit"+root, [("SparseBoundaryRank",NS+".value_mono"),
        ("SparseBoundaryRank",NS+".exclude"),("Rank22Parameters",DATA+".closed"),
        (root,DATA+"."+label+".checked"),(root,DATA+"."+label+".no_matching_ends")])
    receipt = {"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
               "keys":keys,"profiles":sum(len(buckets[k]) for k in keys),"rank_sha256":plan["rank_uint8_sha256"],
               "catalogue_sha256":original["catalogue_sha256"],"axioms":axioms,"exit_status":0}
    if args.index is None:
        receipt["base_files"] = fingerprints()
    (build / (root+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("build", "prior", "compiler"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--index", type=int)
    parser.add_argument("--join", action="store_true")
    run(parser.parse_args())
