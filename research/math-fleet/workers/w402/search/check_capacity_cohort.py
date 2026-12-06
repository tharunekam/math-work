"""Check the 53-module degree-capacity proof, with small independent ground pages."""
import argparse
from pathlib import Path
import json
import os
import re
import shutil

from check_physical_cases import native_environment
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import SUFFIXES, compile_stages, sha


def check_source(text):
    if re.search(rb"\b(?:sorry|admit|axiom|native_decide|sorryAx)\b", text):
        raise ValueError("unexpected assumption or native proof")


def split_case(source, distance, count):
    """Preserve original Good/Segment and final theorem; partition concrete goals."""
    name = f"CapacityDistance{distance}"
    namespace = f"Erdos64BoundedCycles.{name}"
    begin = f"\nnamespace {namespace}\n\nopen SimpleGraph\n\n"
    end = f"\nend {namespace}\n"
    marker = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem page"
    pos = source.index(marker)
    join = source.index("private theorem allRows")
    pattern = re.compile(re.escape(marker) + r"(\d+) : Segment (\d+) (\d+) :=\n  ([^\n]+)\n\n")
    chunks = list(pattern.finditer(source, pos, join))
    if not chunks or "".join(m[0] for m in chunks) != source[pos:join] or begin.strip() not in source[:pos]:
        raise ValueError("unrecognized original page format")
    data = name + "Data"
    files = {data: re.sub(r"(?m)^private ", "", source[:pos]) + end}
    pages, tiles = [], []
    expected = 0
    for number, match in enumerate(chunks):
        page, start, size = map(int, match.groups()[:3])
        if page != number or start != expected or not 1 <= size <= 1024:
            raise ValueError("noncontiguous graph range")
        expected += size
        pieces = []
        for offset in range(0, size, 128):
            length = min(128, size-offset)
            module = f"{name}Tile{len(tiles):03d}"
            theorem = f"tile{len(tiles)}"
            tactic = "by apply eightBlocks <;> decide +kernel" if length == 128 else "by decide +kernel"
            files[module] = (f"import {data}\n" + begin + "set_option maxRecDepth 100000 in\n"
                + "set_option maxHeartbeats 0 in\n"
                + f"theorem {theorem} : Segment {start+offset} {length} :=\n  {tactic}\n" + end)
            pieces.append(theorem)
            tiles.append(module)
        while len(pieces) > 1:
            pieces = [f"(append {pieces[i]} {pieces[i+1]})" if i+1 < len(pieces) else pieces[i]
                      for i in range(0,len(pieces),2)]
        pages.append(f"private theorem page{page} : Segment {start} {size} := {pieces[0]}\n")
    if expected != count:
        raise ValueError("the partition misses a graph row")
    files[name] = "".join(f"import {t}\n" for t in tiles) + begin + "\n".join(pages) + "\n" + source[join:]
    return files, [[data], tiles, [name]]


def prerequisites(data, root, group, source_hashes, context):
    meta = json.loads((root / "index.json").read_bytes())
    if meta["context"] != context or set(meta["modules"]) != set(group):
        raise ValueError("incomplete or unrelated prerequisite artifact")
    for name in group:
        rec = meta["modules"][name]
        if rec["source_sha256"] != source_hashes[name] or name+".olean" not in rec["objects"]:
            raise ValueError("invalid prerequisite source or missing kernel object: "+name)
        for filename, checksum in rec["objects"].items():
            if filename not in {name+s for s in SUFFIXES}:
                raise ValueError("invalid kernel object path")
            raw = (root / filename).read_bytes()
            if sha(raw) != checksum:
                raise ValueError("prerequisite object digest mismatch")
            (data / filename).write_bytes(raw)


def main(worker, mathlib, work, lean_bin, cohort, phase):
    data, out, emit = work/"kernel", work/"receipts", work/"objects"
    for p in (data, out, emit):
        p.mkdir(parents=True, exist_ok=True)
    spec = json.loads((worker/"checker/capacity-kernel-full.json").read_bytes())
    physical = json.loads((worker/"checker/physical-capacity-cases.json").read_bytes())
    sources, hashes = {}, {}
    for name, rec in spec["modules"].items():
        raw = (worker/rec["path"]).read_bytes()
        check_source(raw)
        if sha(raw) != rec["sha256"]:
            raise ValueError("pinned source mismatch: "+name)
        sources[name] = raw
        hashes[name] = sha(raw)
        (data/(name+".lean")).write_bytes(raw)
    common = [name for g in spec["common"] for name in g]
    env = native_environment(worker, data, out, mathlib, lean_bin, spec, common)
    ctx = json.loads((out/"context.json").read_bytes())
    if ctx["worker"] != os.environ["GITHUB_SHA"]:
        raise ValueError("the runner is not checking its immutable generation")
    identity = {k:ctx[k] for k in ("lean","worker","mathlib","canonical","parent_blob")}
    ordinary = {n for n in sources if n != "CapacityFinal" and not re.fullmatch(r"CapacityDistance\d+",n)}
    if set(common) != ordinary or len(common) != len(ordinary):
        raise ValueError("common dependency graph differs")
    if phase == "common":
        stages = spec["common"]
    else:
        prerequisites(data,cohort/"common",common,hashes,identity)
        distances = spec["distances"] if phase == "final" else [int(phase)]
        cats = {case["distance"]:case for case in physical["cases"]}
        if len(set(distances)) != len(distances) or not set(distances) <= set(cats):
            raise ValueError("invalid distance schedule")
        for d in distances:
            name=f"CapacityDistance{d}"
            files, stages = split_case(sources[name].decode("utf-8"),d,cats[d]["rows"])
            for unit, text in files.items():
                raw=text.encode("utf-8")
                check_source(raw)
                hashes[unit]=sha(raw)
                (data/(unit+".lean")).write_bytes(raw)
            if phase == "final":
                prerequisites(data,cohort/f"w402-capacity-{d}-{os.environ['GITHUB_RUN_ID']}",list(files),hashes,identity)
        if phase == "final":
            stages = [["CapacityFinal"]]
    objects={}
    for stage in stages:
        for receipt in compile_stages([stage],data,out,env):
            name=receipt["module"]
            if not receipt["accepted"] or receipt["source_sha256"] != hashes[name]:
                raise ValueError("ordinary kernel rejected or checked a different source")
            if name in spec["exports"]:
                log=(out/(name+".log")).read_text(encoding="utf-8")
                receipt["axioms"]={decl:axiom_audit(log,decl) for decl in spec["exports"][name]}
                write_json(out/(name+".receipt.json"),receipt)
            objects[name]={"source_sha256":hashes[name],"objects":receipt["objects"]}
            for obj,digest in receipt["objects"].items():
                if sha((data/obj).read_bytes()) != digest:
                    raise ValueError("kernel object changed during export")
                shutil.copyfile(data/obj,emit/obj)
            print("W402_CAPACITY_KERNEL "+json.dumps(receipt,sort_keys=True),flush=True)
    write_json(emit/"index.json",{"context":identity,"modules":objects})
    return 0


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("worker","mathlib","work","lean_bin","cohort"):
        parser.add_argument(key,type=lambda raw:Path(raw).resolve())
    parser.add_argument("phase",choices=["common","final",*map(str,range(2,10))])
    raise SystemExit(main(**vars(parser.parse_args())))
