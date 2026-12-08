"""Join the 400-module coordinate proof to the unchanged, full twelve-site consumer."""
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
from types import SimpleNamespace

ROOT = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
DIRECTORY = ROOT/"certificates/diameter-avoidance"
CANONICAL = "76ad2c4885bad279c5fa4afe21d558f857030796"
INTERFACE = "49bc56df365d9cdfdb071343cb7bd92acce1c8e0"
NONAGON = {"run":47992832882,"head":"5a8a99c09f39e675afd7dd9078e4226f696495f7"}
NATIVE = 48024236027
OUTPUT = "w50-coordinate-observer-interface"
ALLOWED = {"propext","Quot.sound","Classical.choice"}
TARGETS = ["Erdos132.CappedEleven."+n for n in (
    "excluded_5471","excluded_5483","seven_roots","eight_roots","nine_roots","twelve_rare_distances")]


def oid(path):
    data=path.read_bytes()
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()


def head(path):
    return subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip()


def verify_nonagon(workspace,work,receipt,plan):
    import canonical_inputs
    from restore_field_shards import api
    run=api(f"actions/runs/{NONAGON['run']}")
    assert run["head_sha"]==NONAGON["head"] and run["path"]==canonical_inputs.WORKFLOWS["nonagon"]
    listdata=api(f"actions/runs/{NONAGON['run']}/artifacts")
    names={a["name"] for a in listdata["artifacts"] if not a["expired"]}
    required={f"nonagon-stock-shard-{i}" for i in range(8)}
    use=required<=names
    if use:
        canonical_inputs.WORKFLOWS={"nonagon":canonical_inputs.WORKFLOWS["nonagon"]}
        canonical_inputs.recover(workspace,work,receipt,plan)
    else:
        folder=workspace/"own"/DIRECTORY/"nonagon/lean"
        pages=[*(f"NonagonGramPage{i:02}" for i in range(40)),
               *(f"NonagonOrbitPage{i:02}" for i in range(64))]
        assert all((folder/(page+".lean")).is_file() for page in pages)
        (receipt/"nonagon-source-fallback.json").write_text(json.dumps({
            "source_commit":CANONICAL,"producer":NONAGON,"unavailable":sorted(required-names),
            "source_blobs":{page:oid(folder/(page+".lean")) for page in pages}},indent=2)+"\n")
    return use


def compatible_objects(workspace,work,receipt,checked,lock,info,worktree):
    """Accept compatible, source-identical output from the pinned coordinate kernel only."""
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    name=f"{OUTPUT}-{NATIVE}"
    dep={"run":NATIVE,"expected_commit":INTERFACE,"expected_name":name,"lean":version}
    record=receipt/"coordinate-object-cache.json"
    def done(reason,count=0):
        dep.update(reason=reason,accepted_objects=count)
        record.write_text(json.dumps(dep,indent=2)+"\n")
    from restore_field_shards import api
    run=api(f"actions/runs/{NATIVE}")
    assert run["head_sha"]==INTERFACE and run["path"]==".github/workflows/w50-coordinate-observer-interface.yml"
    listed=api(f"actions/runs/{NATIVE}/artifacts")["artifacts"]
    candidate=[a for a in listed if a["name"]==name and not a["expired"]]
    if not candidate:
        done("source fallback because the verified interface archive is unavailable")
        return
    assert len(candidate)==1
    source=work/"download-coordinate-cache"
    command=["gh","run","download",str(NATIVE),"--repo","tharunekam/math-work",
             "--name",name,"--dir",str(source)]
    if subprocess.run(command).returncode:
        done("source fallback after archive download failed")
        return
    dep["artifact_id"]=candidate[0]["id"]
    native=source/"receipt.json"
    if not native.is_file() or not (source/"grade-run.json").is_file():
        done("source fallback because the native archive has no complete receipt")
        return
    data=json.loads(native.read_bytes())
    origin=json.loads((source/"grade-run.json").read_bytes())
    assert origin["harness"]==INTERFACE and str(origin["run"])==str(NATIVE)
    assert origin["providers"]==lock["providers"]
    if data.get("lean")!=version or data.get("formal")!=checked["FORMAL"] or data.get("mathlib")!=checked["MATHLIB"]:
        done("source fallback because this native compiler or dependency release differs")
        return
    assert data["lock_sha256"]==digest(workspace/"interface"/DIRECTORY/"twelve/witnesses/axes/coordinate-interface-sources.json")
    restored=set()
    for name,row in info.items():
        prev=data["modules"].get(name,{})
        if (not prev.get("accepted") or prev.get("source_sha256")!=row["sha256"]
                or not set(row["imports"])<=restored or not set(prev.get("axioms",[]))<=ALLOWED):
            continue
        stem=Path(*name.split("."))
        base=source/"build"/stem
        main=base.with_suffix(".olean")
        if not main.is_file() or digest(main)!=prev.get("olean_sha256"):
            continue
        if name==lock["target"] and set(prev.get("declarations",[]))!=set(lock["theorems"]):
            continue
        for suffix in checked["OBJECT_SUFFIXES"]:
            obj=Path(str(base)+suffix)
            if obj.is_file():
                shutil.copyfile(obj,worktree/(str(stem)+suffix))
        restored.add(name)
    done("native object receipt and full direct dependency chain checked",len(restored))


def coordinate_sources(workspace,work,receipt,sources):
    axes=workspace/"interface"/DIRECTORY/"twelve/witnesses/axes"
    assert head(workspace/"interface")==INTERFACE
    checker=runpy.run_path(str(axes/"grade_coordinate_interface.py"))
    lock=json.loads((axes/"coordinate-interface-sources.json").read_bytes())
    org=work/"coordinate-providers"
    org.mkdir()
    for name,checkout in {"own":"coord-own","canonical":"coord-canonical",
                           "legacy":"original","upstream":"coord-upstream"}.items():
        assert head(workspace/checkout)==lock["providers"][name]["commit"]
        (org/name).symlink_to(workspace/checkout,target_is_directory=True)
    worktree=work/"coordinate-sources"
    worktree.mkdir()
    args=SimpleNamespace(blobs=None,workspace=org,research_repo=None,upstream_repo=None)
    info=checker["prepare"](args,lock,axes,worktree)
    assert len(info)==400 and lock["target"]=="CappedActualObservers"
    assert lock["theorems"]==["Erdos132.CappedStar.hex_unit_partner","Erdos132.CappedStar.hept_three"]
    assert info[lock["target"]]["source_blob"]=="0aab2d89180b8120fa02463147e7b8b082726c9f"
    for name in info:
        sources[name]=worktree/(str(Path(*name.split(".")))+".lean")
    (receipt/"coordinate-source-lock.json").write_text(json.dumps({
        "authority":INTERFACE,"providers":lock["providers"],"target":lock["target"],"sources":info},indent=2)+"\n")
    compatible_objects(workspace,work,receipt,checker,lock,info,worktree)
    return [worktree]


def run():
    workspace=Path(sys.argv[1]).resolve()
    receipt=Path(sys.argv[3]).resolve()
    assert sys.argv[4]=="canonical12" and head(workspace/"own")==CANONICAL
    directory=workspace/"own"/DIRECTORY
    base=directory/"grade.py"
    assert oid(base)=="825a4f4f4eafeee2581152fab615a166e08a51a7"
    root=directory/"twelve/TwelveCanonical.lean"
    assert oid(root)=="ade69baa4b0d01c7cabf33f5b5d781973c6736e7"
    assert oid(directory/"twelve/Capped52FieldRoots.lean")=="dd45043d3ceffc9184b05a1ebe00771a1b20b9b8"
    assert re.findall(r"^#print axioms (\S+)",root.read_text(),re.M)==TARGETS
    source=base.read_text()
    old='''    from canonical_inputs import recover, restore_original_star
    dependency_plan = json.loads((own/"certificates/diameter-avoidance/twelve/native-join-inputs.json").read_text())
    recover(workspace, work, receipt, dependency_plan)'''
    new='''    from coordinate_twelve_join import NONAGON, verify_nonagon, coordinate_sources
    dependency_plan = {"nonagon":NONAGON}
    have_nonagon=verify_nonagon(workspace,work,receipt,dependency_plan)'''
    pairs=[(old,new),
           ('if scope in {"cycle","twelve","five","canonical12"}:',
            'if scope in {"cycle","twelve","five"} or (scope=="canonical12" and have_nonagon):'),
           ("restore_original_star(workspace, work, evidence, sources, fallback, dependency_plan, receipt)",
            "coordinate_sources(workspace, work, receipt, sources)")]
    for before,after in pairs:
        assert source.count(before)==1,before
        source=source.replace(before,after)
    sys.path[:0]=[str(Path(__file__).resolve().parent),str(directory)]
    exec(compile(source,str(base),"exec"),{"__name__":"__main__","__file__":str(base)})
    result=json.loads((receipt/"grade.json").read_bytes())
    assert result["targets"]==["TwelveCanonical"] and result["scope"]=="canonical12"
    assert (receipt/"TwelveCanonical.lean").read_bytes()==root.read_bytes()
    logs=(receipt/"TwelveCanonical.log").read_text()
    actual=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",logs,re.M)
    assert actual==TARGETS and "sorryAx" not in logs and "warning:" not in logs
    axioms={a for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",logs) for a in re.findall(r"[\w.]+",group)}
    assert axioms<=ALLOWED
    (receipt/"coordinate-twelve-final.json").write_text(json.dumps({"commit":CANONICAL,
        "coordinate_interface":INTERFACE,"source_blob":oid(root),"command":sys.argv,
        "lean":result["stock_kernel"],"declarations":actual,"axioms":sorted(axioms),"exit":0},indent=2)+"\n")


if __name__=="__main__":
    run()
