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

from generate import Domain, NS, base

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import COMPILER, PIN, audit, kernel

HALF = int(os.environ.get("HALF", "40"))
LANES = int(os.environ.get("LANES", "40"))
ORIGINAL = "fc105956bbf4a0a863ba88fad6ab32f2a39f6081"


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def prepare(build, prior):
    assert json.loads((build / "plan.json").read_bytes())["worker"] == ORIGINAL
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
    folder = (build/"midcases") if (build/"midcases").is_dir() else None
    domain = Domain(HALF,folder)
    base(build,domain.upper)
    kernel(build, "WideBase")
    if (build/"MidWitnesses.lean").is_file():
        kernel(build,"MidWitnesses")
    plan = domain.plan(LANES)
    plan.update(worker=os.environ["GITHUB_SHA"], physical_sha256=domain.receipt["physical_sha256"],
                base_axioms=audit(build,"AuditWideBase",[("WideBase",NS+"."+name) for name in ("caps_sound","close","step","upper")]))
    dump(build / "wide-plan.json", plan)

def lane(build,plan,index):
    assert 0<=index<LANES
    domain=Domain(plan["half"], (build/"midcases") if (build/"midcases").is_dir() else None)
    front=domain.front()
    assert [list(p) for p,words in front]==plan["roots"]
    modules=[]; decls=[]; groups=plan["bins"][index]
    for j in groups:
        p,words=front[j]
        assert len(words)==plan["counts"][j]
        names=domain.classifier(j,p,words,build)
        for n in names:kernel(build,n)
        modules.extend(names)
        decls.append((names[-1],NS+"."+names[-1]+"_safe"))
    name=f"AuditWideLane{index:02}"
    checked=audit(build,name,decls)
    receipt=f"wide-lane{index:02}.json"
    dump(build/receipt,dict(worker=plan["worker"],lane=index,groups=groups,public_axioms=checked,
         profiles=sum(plan["counts"][i] for i in groups),exit_status=0))
    with tarfile.open(f"wide-lane-{index:02}.tar.gz","w:gz",compresslevel=2) as tape:
        for n in modules:
            for ext in (".lean",".olean",".log",".command"):
                leaf=n+ext;tape.add(build/leaf,arcname=leaf)
        for leaf in (name+".lean",name+".jsonl",name+".command",receipt):
            tape.add(build/leaf,arcname=leaf)

def join(build,plan,version):
    domain=Domain(plan["half"], (build/"midcases") if (build/"midcases").is_dir() else None)
    numbered=[];total=0
    for j in range(LANES):
        r=json.loads((build/f"wide-lane{j:02}.json").read_bytes())
        assert r["worker"]==plan["worker"] and r["lane"]==j and r["groups"]==plan["bins"][j]
        numbered.extend(r["groups"]);total+=r["profiles"]
    assert sorted(numbered)==list(range(len(plan["roots"]))) and total==len(domain.words)
    modules=domain.join(plan,build)
    for n in modules:kernel(build,n)
    width=2*domain.half
    decls=[(modules[-1],NS+"."+key+str(width)) for key in ("upper","through")]
    if (build/"MidWitnesses.lean").is_file():
        sharp_module=f"Wide{width}Sharp"
        sharp_decl=f"sharp{width}"
        source=(f"import {modules[-1]}\nimport MidWitnesses\n\nnamespace {NS}\n"
                f"open FourTermInterval FourTermInterval.Endpoint\n"
                f"theorem {sharp_decl} : Upper {width} {domain.upper} ∧ "
                f"(∃ s : Nat → Bool, Free s {width} ∧ count s 0 {width} = {domain.upper}) :=\n"
                f"  ⟨upper{width}, Erdos142Interval90.MiddleWitness.witness{width}⟩\n"
                f"#print axioms {sharp_decl}\nend {NS}\n")
        (build/(sharp_module+".lean")).write_text(source)
        kernel(build,sharp_module)
        decls.append((sharp_module,NS+"."+sharp_decl))
    verdict=audit(build,"AuditWideEnd",decls)
    sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob("Wide*.lean"))}
    dump(build/"wide-receipt.json",dict(worker=plan["worker"],compiler=version,upper=domain.upper,width=width,
         profiles=total,frontiers=len(numbered),physical_sha256=plan["physical_sha256"],sources=sources,
         axioms=verdict,exit_status=0))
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
        plan = json.loads((build / "wide-plan.json").read_bytes())
        assert plan["worker"] == os.environ["GITHUB_SHA"]
        if args.mode == "lane":
            lane(build, plan, args.index)
        else:
            join(build, plan, compiler)
