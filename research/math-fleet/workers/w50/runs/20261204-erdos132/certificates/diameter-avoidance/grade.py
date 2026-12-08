"""Grade the cardinality-uniform diameter-independent subsets against the original statement."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

workspace, work, receipt = [Path(arg).resolve() for arg in sys.argv[1:4]]
scope=sys.argv[4] if len(sys.argv)>4 else "general"
if scope not in {"general","preflight","cycle","twelve","models","five","capped","canonical12"}:
    raise ValueError("unknown proof scope: "+scope)
full=scope in {"general","twelve","five","canonical12"}
root = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
own, evidence, peer = [workspace / k / root for k in ("own","evidence","peer")]
work.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
proj = workspace / "formal"
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
pins = {"evidence":"69ef22a0fd36494ad8d2926ff01fa0ad5aa8d86c",
        "peer":"a86523e635e106a995ea5c41a8dad65e30060727",
        "upstream":"a70c833f611dce032da1f20f5d94ffe4f0662726","formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53"}
if scope in {"five","canonical12"}:
    pins.update(primary="6e8fa2541f4853486857130c5bc82f5bd4694909",
                provider="dc65c2b4647c2d9499a95f19e8661699111293bc")
if scope == "canonical12":
    pins["original"] = "b911e3058a333962266010341efc58c06f80eb45"
    pins["upstream"] = "f375e8523687d2cdeed653cba81a10d9228a38b9"
for directory,value in pins.items():
    assert git(workspace/directory,"rev-parse","HEAD") == value
assert (proj/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
assert git(proj/".lake/packages/mathlib","rev-parse","HEAD") == "0df444a360eaa60ab8c11dca51a86af692955474"
statement = workspace/"upstream/statements/erdos-132.lean"
assert git(workspace/"upstream","hash-object",str(statement)) == "dbd51d6176978b2a6a89be618e5deb0843295f57"
sys.path[:0] = [str(evidence/"certificates"),str(evidence/"checks")]
sources={}
locations=[]
records=[]
if full:
    from assemble_nine_ten import main as assemble
    release=evidence/"certificates/nine-ten-checked-release.json"
    assert sha(release) == "e9004b9eb6299d1250ffefe9bd3955d204e9702eaee84a1d48868c706a33cf89"
    locations=assemble(release,work/"nine-ten",evidence)
    records=json.loads(release.read_text())["artifacts"]
    import importlib.util
    aggregate=evidence/"certificates/cocircular-two-thirds/aggregate"
    loader=importlib.util.spec_from_file_location("circle_aggregate",aggregate/"grade.py")
    circle=importlib.util.module_from_spec(loader)
    loader.loader.exec_module(circle)
    circle.prepare()
    sources={name:circle.source(name) for name in circle.MOD}
    # The aggregate inventory also proves a statement-only canonical projection.
    # Compile the unchanged upstream reductions here with their original upstream statement.
    major="OMAReductions.R_erdos_132_R1"
    sources[major]=circle.DATA/"upstream-originals"/circle.local(major).with_suffix(".lean")
    sources["OMAStatements.S_erdos_132"]=statement
    assert sha(sources[major]) == circle.MOD[major]["sha256"]
from collections import defaultdict
fallback=defaultdict(list)
for path in evidence.rglob("*.lean"):
    if "verification" not in path.relative_to(evidence).parts:
        fallback[path.stem].append(path)
odd=peer/"certificates/five-colour/hereditary/two-anchors/all-odd-structure/modules.json"
for item in json.loads(odd.read_text())["modules"]:
    if item["repository"]=="paper" and item["name"] not in sources:
        path=workspace/"peer"/item["file"]
        if sha(path)!=item["sha256"]:
            raise ValueError("odd-diameter source mismatch: "+item["name"])
        sources[item["name"]]=path
general=["RareDiameterAvoidance","RareDiameterMajority","RareDiameterEvenBoundary"]
geometry=["NonagonCubicSound","NonagonRowRecovery","NonagonMeasured"]
joined=["NonagonArchive","NonagonPhysical"]
models=["TwelveEightObstruction","TwelveMeasured","TwelveEightAtlas","TwelveNinePhysicalFrequency","TwelveNineAtlas","TwelveEightAndSparseNine","TwelveAllModels","TwelveRechart"]
new={"canonical12":["TwelveCanonical"],"capped":["CappedElevenMeasured","CappedElevenRechart","CappedElevenPrefix","CappedSevenObstruction","CappedSevenAtlas","Capped52FieldRoots"],"models":models,"five":["TwelvePaletteReduction","TwelvePhysicalInputs","TwelveFiveColours","TwelveDeletedDiameter"],"general":general,"preflight":geometry,"cycle":geometry+joined,
     "twelve":general+geometry+joined+["RareDiameterTwelve"]}[scope]
for name in general+["RareDiameterTwelve"]:
    sources[name]=own/"certificates/integration"/(name+".lean")
nonagon=own/"certificates/diameter-avoidance/nonagon/lean"
for path in nonagon.glob("*.lean"):
    sources[path.stem]=path
if scope in {"models","five","capped","canonical12"}:
    for path in (own/"certificates/integration").glob("*.lean"):
        sources.setdefault(path.stem,path)
    for path in (own/"certificates/diameter-avoidance/twelve").glob("*.lean"):
        sources[path.stem]=path
if scope == "canonical12":
    for path in (own/"certificates/diameter-avoidance/twelve/pages").glob("*.lean"):
        sources[path.stem] = path
    for path in (own/"finite").glob("*.lean"):
        sources.setdefault(path.stem, path)
    original = workspace/"original"/root
    for directory in (original/"finite", original/"certificates/nine-projective"):
        for path in directory.glob("*.lean"):
            sources.setdefault(path.stem, path)
if scope in {"five","canonical12"}:
    primary,provider=[workspace/k/root for k in ("primary","provider")]
    sys.path[:0]=[str(primary/"certificates"),str(primary/"checks")]
    from restore_field_shards import api
    classifier=provider/"certificates/five-colour/four-colour-amalgamation"
    import importlib.util
    compact_spec=importlib.util.spec_from_file_location("w50_compact_release",own/"checks/verify_eleven_residuals.py")
    compact_release=importlib.util.module_from_spec(compact_spec)
    compact_spec.loader.exec_module(compact_release)
    compact=api(f"actions/runs/{compact_release.COMPACT_RUN}")
    if (compact["head_sha"]!=compact_release.COMPACT_WORKFLOW_COMMIT or
            compact["path"]!=".github/workflows/w50-compact-four-colour-physical.yml"):
        raise ValueError("unexpected compact classification producer")
    if compact["conclusion"]=="success":
        locations.insert(0,compact_release.load_compact(evidence,primary,provider,work,receipt))
    else:
        generated=work/"classification"
        generated.mkdir()
        for script in ("emit_lean.py","emit_geometry.py"):
            subprocess.run([sys.executable,str(classifier/script),str(primary/"certificates/models.tsv"),
                            str(generated)],check=True)
        for path in generated.glob("*.lean"):
            sources[path.stem]=path
        for name in ("AmalgamationBatch","AmalgamationGeometry","AmalgamationTransport"):
            sources[name]=classifier/(name+".lean")
        sources["DenseSixRetained"]=classifier.parent/"dense-nine/DenseSixRetained.lean"
if scope == "canonical12":
    from canonical_inputs import recover, restore_original_star
    dependency_plan = json.loads((own/"certificates/diameter-avoidance/twelve/native-join-inputs.json").read_text())
    recover(workspace, work, receipt, dependency_plan)
if scope in {"cycle","twelve","five","canonical12"}:
    expected={f"NonagonGramPage{i:02}" for i in range(40)}|{f"NonagonOrbitPage{i:02}" for i in range(64)}
    found=set()
    shards=sorted((workspace/"arithmetic").glob("nonagon-stock-shard-*"))
    if len(shards)!=8:
        raise ValueError("eight matching native arithmetic shard receipts required")
    for shard in shards:
        nonagon_commit = dependency_plan["nonagon"]["head"] if scope == "canonical12" else os.environ["GITHUB_SHA"]
        if (shard/"research-commit.txt").read_text().strip()!=nonagon_commit:
            raise ValueError("arithmetic proof built from a different commit")
        if (shard/"exit-status.txt").read_text().strip()!="0":
            raise ValueError("incomplete arithmetic proof shard")
        subprocess.run(["sha256sum","--strict","--quiet","-c","SHA256SUMS"],cwd=shard,check=True)
        for source in shard.glob("Nonagon*.lean"):
            if sha(source)!=sha(nonagon/source.name) or not (shard/(source.stem+".olean")).is_file():
                raise ValueError("wrong arithmetic source or missing object: "+source.name)
            if source.stem not in expected:
                continue
            if source.stem in found:
                raise ValueError("duplicate graded page "+source.stem)
            found.add(source.stem)
            decl=("checked" if "GramPage" in source.stem else "covered")+source.stem[-2:]
            log=(shard/(source.stem+".log")).read_text()
            if "'Erdos132.NonagonGram."+decl+"'" not in log:
                raise ValueError("missing exact arithmetic declaration "+decl)
            subprocess.run([sys.executable,str(evidence/"checks/audit_lean_log.py"),str(source),
                            str(shard/(source.stem+".log"))],check=True)
    if found!=expected:
        raise ValueError("missing arithmetic declarations: "+str(expected-found))
    locations=shards+locations
if scope == "canonical12":
    locations = restore_original_star(workspace, work, evidence, sources, fallback, dependency_plan, receipt) + locations
upstream = "f4d47a3d6b2669d176ee3e05ba47c4559a953984"
if full:
    provider_dir = work / "fishburn-provider"
    provider_dir.mkdir()
    original = provider_dir / "upstream.lean"
    published = provider_dir / "ConvexRigidityPublished.lean"
    endpoint = f"repos/lefttosolve2/open-math-agents/contents/proofs/erdos-132.R1.H1.R1.H3.lean?ref={upstream}"
    with original.open("wb") as destination:
        subprocess.run(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", endpoint], stdout=destination, check=True)
    subprocess.run([sys.executable, str(evidence / "certificates/near-convex/prepare_provider.py"),
                    str(original), str(published)], check=True)
    if hashlib.sha256(published.read_bytes()).hexdigest() != "19fed62a92383e535b6237c97ab66aa61ca126197523f29d0040f150317c7c72":
        raise ValueError("canonical Fishburn provider mismatch")
    sources["ConvexRigidityPublished"]=published
kernel=work/"local"
kernel.mkdir()
search = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(kernel),*map(str,locations),*search]))
(kernel/"OMAStatements").mkdir()
canonical=kernel/"OMAStatements/S_erdos_132.lean"
shutil.copyfile(statement,canonical)
subprocess.run(["lean","-j1","-o","OMAStatements/S_erdos_132.olean","OMAStatements/S_erdos_132.lean"],
               cwd=kernel,env=env,check=True)
leanver = subprocess.check_output(["lean","--version"],env=env,text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in leanver
reports,done,active={},{"OMAStatements.S_erdos_132"},set()
def visit(name):
    if name in done: return
    if name in active: raise ValueError("cyclic import "+name)
    src = sources.get(name)
    if src is None and name in fallback:
        candidates=fallback[name]
        if len({sha(p) for p in candidates}) != 1:
            raise ValueError("ambiguous original sources: " + str(candidates))
        src=candidates[0]
    for location in ([] if name in new else locations):
        old, obj=location/(name+".lean"),location/(name+".olean")
        if obj.is_file() and old.is_file() and (src is None or sha(src)==sha(old)):
            reports[name]={"source_sha256":sha(old),"prior_checked_object_sha256":sha(obj)}
            done.add(name)
            return
    if src is None:
        if name.split(".")[0] in {"Mathlib","Init","Batteries","Lean","Std","Aesop","Qq","ProofWidgets","FormalConjectures","OMAStatements"}:
            return
        raise FileNotFoundError("missing public import "+name)
    active.add(name)
    for line in src.read_text().splitlines():
        match=re.match(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)",line)
        if match:
            for imp in match.group(1).split("--")[0].split(): visit(imp)
    active.remove(name)
    file = Path(*name.split("."))
    (kernel/file).parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,kernel/file.with_suffix(".lean"))
    cmd=["lean","-j1","-s","65536","-o",str(file.with_suffix(".olean")),str(file.with_suffix(".lean"))]
    log=receipt/(name+".log")
    print("+"," ".join(cmd),"source SHA256",sha(src),flush=True)
    with log.open("w") as f:
        p=subprocess.run(cmd,cwd=kernel,env=env,stdout=f,stderr=subprocess.STDOUT)
    print(log.read_text(),end="",flush=True)
    reports[name]={"source_sha256":sha(src),"command":cmd,"exit_status":p.returncode,
                   "stdout_sha256":sha(log)}
    (receipt/"modules.json").write_text(json.dumps(reports,indent=2)+"\n")
    p.check_returncode()
    subprocess.run([sys.executable,str(evidence/"checks/audit_lean_log.py"),str(src),str(log)],check=True)
    done.add(name)
for name in new:
    visit(name)
    log=(receipt/(name+".log")).read_text()
    expected=re.findall(r"^#print axioms (\S+)",sources[name].read_text(),re.M)
    actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
    if len(actual)!=len(expected) or set(actual)!=set(expected) or not expected or "warning:" in log:
        raise ValueError("incomplete native axiom reports for "+name)
    shutil.copyfile(sources[name],receipt/(name+".lean"))
(receipt/"grade.json").write_text(json.dumps({"stock_kernel":leanver,"sources":pins,
    "candidate":git(workspace/"own","rev-parse","HEAD"),"nine_ten_providers":records,
    "modules_checked_or_restored":len(reports),"targets":new,"statement_blob":"dbd51d6176978b2a6a89be618e5deb0843295f57",
    "scope":scope,"fishburn_commit":upstream if full else None},indent=2)+"\n")
