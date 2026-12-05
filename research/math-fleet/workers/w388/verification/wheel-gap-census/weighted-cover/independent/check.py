"""Compile every certified residue case independently and assemble the original conclusion."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, time

parser = argparse.ArgumentParser()
parser.add_argument("wheel", type=Path)
parser.add_argument("archive", type=Path)
parser.add_argument("build", type=Path)
parser.add_argument("results", type=Path)
args = parser.parse_args()
wheel, archive, build, results = (p.resolve() for p in (args.wheel,args.archive,args.build,args.results))
build.mkdir(exist_ok=True, parents=True)
for sub in ("source","olean","stdout","receipts"):
    (results/sub).mkdir(exist_ok=True, parents=True)
version = subprocess.check_output(["lean","+leanprover/lean4:v4.33.1","--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
meta = json.loads((archive/"exact/ARCHIVE.json").read_bytes())
assert meta["run_id"] == 47546648904 and meta["artifact_sha256"] == "96cd019be4788c028db0dcc05f789aaf836597724ce7cc90c639214e046a395e"
digest = lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
# The official receipt hashes 17 generated files and four versioned source modules.
generated = {path.name: path for path in (archive / "generated").glob("*.lean")}
versioned = {name: wheel / name for name in (
    "WeightedCapacity.lean", "WeightPacked.lean", "WeightParity.lean", "Exact73.lean"
)}
assert len(generated) == 17 and not (generated.keys() & versioned.keys())
inputs = {**generated, **versioned}
expected_digests = {
    name: checksum for checksum, name in (
        line.split() for line in meta["original_generated_sha256"].strip().splitlines()
    )
}
assert inputs.keys() == expected_digests.keys() and len(inputs) == 21
for name, source in inputs.items():
    assert digest(source) == expected_digests[name], name
    shutil.copyfile(source, build / name)
groups={}
for original in sorted((archive/"generated").glob("WeightCase*.lean")):
    s=original.read_text()
    marks=list(re.finditer(r"^private def (case_[\d_]+)_weights ",s,re.M))
    assert marks
    head=s[:marks[0].start()]
    end=s.index("end WheelWeighted73")
    members=[]
    for j,mark in enumerate(marks):
        name=mark[1]
        module="WeightSingle"+name[5:]
        source=head+s[mark.start():(marks[j+1].start() if j+1<len(marks) else end)]+"end WheelWeighted73\n"
        if name=="case_0_0_0":
            module="PackedProbe"
            source=(wheel/"method/PackedProbe.lean").read_text()
        (build/(module+".lean")).write_text(source)
        members.append((module,name))
    groups[original.stem]=members
    (build/original.name).write_text("prelude\n"+"".join("import "+name+"\n" for name,_ in members))
all_cases=[pair for members in groups.values() for pair in members]
expected={"case_"+"_".join(map(str,rs)) for rs,_ in json.loads((wheel/"weighted-73.json").read_bytes())}
assert len(expected)==125 and len(all_cases)==125 and {name for _,name in all_cases}==expected

def compile(module, expected_theorem=None):
    name=module+".lean"
    args=["lean","+leanprover/lean4:v4.33.1","-j1","-M300","-DElab.async=false","-DwarningAsError=true","--json","-o",module+".olean",name]
    env={**os.environ,"LEAN_PATH":str(build),"MALLOC_ARENA_MAX":"1"}
    start=time.monotonic()
    log=results/"stdout"/(module+".jsonl")
    with log.open("w") as out:
        run=subprocess.run(args,cwd=build,env=env,stdout=out,stderr=subprocess.STDOUT)
    elapsed=round(time.monotonic()-start,3)
    data={"cwd":str(build),"argv":args,"LEAN_PATH":str(build),"lean_version":version,"exit":run.returncode,
          "elapsed_seconds":elapsed,"source_sha256":digest(build/name),"stdout_sha256":digest(log)}
    shutil.copyfile(build/name,results/"source"/name)
    if run.returncode:
        print(log.read_text(),flush=True)
    else:
        obj=build/(module+".olean")
        data["olean_sha256"]=digest(obj)
        shutil.copyfile(obj,results/"olean"/obj.name)
    (results/"receipts"/(module+".json")).write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")
    assert run.returncode==0, (module,run.returncode)
    lines=[json.loads(row) for row in log.read_text().splitlines()]
    for msg in lines:
        assert msg["severity"]=="information"
        statement=msg["data"]
        match=re.search(r"depends on axioms: \[([^\]]*)\]$", statement)
        assert "does not depend on any axioms" in statement or (match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}), statement
    if expected_theorem is not None:
        assert len(lines)==1 and "'WheelWeighted73."+expected_theorem+"'" in lines[0]["data"]
    print(module,"exit 0",elapsed,flush=True)

for module in ("WeightedCapacity","WeightPacked","WeightDomain"):
    compile(module)
for module,name in all_cases:
    compile(module,name)
for group in groups:
    compile(group)
compile("WeightAll","no_odd_cover")
summary={"standard_axioms_only":True,"source_workflow":47546648904,"original_generated_modules_verified":17,"additional_pinned_modules_verified":4,
         "independently_compiled_cases":len(all_cases),"separate_import_groups":len(groups),
         "assembled_theorem":"WheelWeighted73.no_odd_cover","lean_version":version,"exit":0}
(results/"SUMMARY.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(summary)
