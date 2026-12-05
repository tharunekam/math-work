"""Kernel-check the complete classification of dense half-intervals and their physical bounds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

from generate import LANES, final, make_plan, read_cases, render_front, render_physical, render_root, write_base

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import COMPILER, PIN, audit, kernel

NS = "Erdos142Interval90.Short78."
ORIGINAL = "fc105956bbf4a0a863ba88fad6ab32f2a39f6081"
PHYSICAL = "9922ec00751f5b9f9c51b5f74ff8a8a9b57ea53a17c0b13c23ed3ffdd1d754d7"


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def prepare(build, prior):
    assert json.loads((build / "plan.json").read_bytes())["worker"] == ORIGINAL
    assert hashlib.sha256((HERE / "physical39.jsonl.gz").read_bytes()).hexdigest() == PHYSICAL
    for name, digest in (
        ("EndpointReduction", "8b4a9f53d32faa50ff881fcb58d35bc3b971a08d"),
        ("IntervalMonotone", "0b9c300690d11d293cd8675eb836c66df7515be0"),
    ):
        raw = (prior / (name + ".lean")).read_bytes()
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == digest
        (build / (name + ".lean")).write_bytes(raw)
        kernel(build, name)
    for folder, name in (("lean", "Parity"), ("lean", "Orientation"), ("span", "Dense33Base")):
        fname = name + ".lean"
        shutil.copyfile(HERE.parent / folder / fname, build / fname)
        kernel(build, name)
    write_base(build)
    kernel(build, "Short78Base")
    plan = make_plan()
    assert len(read_cases()) == plan["positive"] == 359
    assert plan["nodes"] == 2980588
    plan.update(worker=os.environ["GITHUB_SHA"], physical_sha256=PHYSICAL,
                catalogue_sha256=hashlib.sha256((HERE / "words39.json").read_bytes()).hexdigest())
    dump(build / "short78-plan.json", plan)


def lane(build, plan, index):
    assert 0 <= index < LANES
    modules = []
    declarations = []
    assigned = plan["bins"][index]
    for root in assigned:
        batch = render_front(root, plan["roots"][root], build)
        for name in batch:
            kernel(build, name)
        modules.extend(batch)
        declarations.append((batch[-1], NS + batch[-1] + "_ok"))
    physical = render_physical(index, build)
    kernel(build, physical)
    modules.append(physical)
    declarations.append((physical, NS + physical + ".family"))
    audit_name = f"AuditShort78Lane{index:02}"
    verdict = audit(build, audit_name, declarations)
    receipt = f"short78-lane{index:02}.json"
    dump(build / receipt, dict(worker=plan["worker"], lane=index, frontiers=assigned,
         physical=physical, axioms=verdict, exit_status=0))
    with tarfile.open(f"short78-lane-{index:02}.tar.gz", "w:gz", compresslevel=2) as archive:
        for name in modules:
            for extension in (".lean", ".olean", ".log", ".command"):
                leaf = name + extension
                archive.add(build / leaf, arcname=leaf)
        for leaf in (receipt, audit_name+".lean", audit_name+".jsonl", audit_name+".command"):
            archive.add(build / leaf, arcname=leaf)


def join(build, plan, compiler):
    seen = []
    for index in range(LANES):
        receipt = json.loads((build / f"short78-lane{index:02}.json").read_bytes())
        assert receipt["worker"] == plan["worker"] and receipt["lane"] == index
        assert receipt["frontiers"] == plan["bins"][index]
        assert receipt["physical"] == f"Short78Physical{index:02}"
        seen.extend(receipt["frontiers"])
    assert sorted(seen) == list(range(len(plan["roots"])))
    render_root(plan["roots"], build)
    kernel(build, "Short78Classified")
    final(build)
    kernel(build, "Short78Complete")
    declarations = [("Short78Classified", NS+"classified"),
                    ("Short78Complete", NS+"upper78"), ("Short78Complete", NS+"shorter_than_79")]
    checked = audit(build, "AuditShort78Complete", declarations)
    sources = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob("Short78*.lean"))}
    dump(build / "short78-receipt.json", dict(worker=plan["worker"], compiler=compiler,
         catalogue=plan["catalogue_sha256"], physical=plan["physical_sha256"], profiles=plan["positive"],
         nodes=plan["nodes"], frontier_count=len(seen), axioms=checked, sources=sources, exit_status=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("prepare", "lane", "join"))
    parser.add_argument("build", type=Path)
    parser.add_argument("--prior", type=Path)
    parser.add_argument("--index", type=int)
    args = parser.parse_args()
    build = args.build.resolve()
    compiler = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
    assert COMPILER in compiler
    if args.mode == "prepare":
        prepare(build, args.prior)
    else:
        plan = json.loads((build / "short78-plan.json").read_bytes())
        assert plan["worker"] == os.environ["GITHUB_SHA"]
        if args.mode == "lane":
            lane(build, plan, args.index)
        else:
            join(build, plan, compiler)
