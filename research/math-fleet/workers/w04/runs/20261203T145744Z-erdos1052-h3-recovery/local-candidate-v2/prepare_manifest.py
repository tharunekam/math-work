"""Freeze candidate HEAD, its complete registered import closure and stock checker inputs."""
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess

ROOT = Path(__file__).resolve().parent
C = ROOT / "checkout"
RT = ROOT.parent.parent / "lean-runtime"
H = "c70e934a2b4605746b8c467079ff16b3a13d48e2"
BASE = "fc3b32490b13830828225e2c908b8b77b3d5c074"
ID = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3"
TARGET = "proofs/"+ID+".lean"
HASH = "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360"
def git(*args, folder=C):
    return subprocess.check_output(["git","--no-lazy-fetch","--no-optional-locks","-C",str(folder),*args])
def sha(b): return hashlib.sha256(b).hexdigest()
def oid(kind,b): return hashlib.sha1(kind.encode()+b" "+str(len(b)).encode()+b"\0"+b).hexdigest()
def save(name,value): (ROOT/name).write_text(json.dumps(value,indent=2)+"\n")
def tree_entries(*paths):
    out={}
    for row in git("ls-tree","-r","-z",H,"--",*paths).split(b"\0"):
        if row:
            meta,name=row.split(b"\t",1)
            mode,typ,blob=meta.decode().split()
            assert typ=="blob"
            out[name.decode()]=(mode,blob)
    return out
def module(path):
    prefix="OMAReductions.R_" if path.startswith("reductions/") else "OMAStatements.S_"
    return prefix+re.sub(r"[^A-Za-z0-9_]","_",Path(path).stem)
def imports(raw):
    return [m for line in raw.decode().splitlines() if re.match(r"^\s*(?:public\s+)?import\s+",line)
            for m in re.sub(r"^\s*(?:public\s+)?import\s+","",line).split("--",1)[0].split()]
def main():
    raw=git("cat-file","commit",H)
    assert raw==(ROOT/"commit.raw").read_bytes() and oid("commit",raw)==H and git("rev-parse","HEAD").decode().strip()==H
    parents=re.findall(rb"(?m)^parent ([a-f0-9]{40})$",raw.split(b"\n\n",1)[0])
    tree=git("rev-parse",H+"^{tree}").decode().strip()
    assert parents==[BASE.encode()] and tree=="7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a"
    assert git("diff-tree","--no-commit-id","--name-status","-r",BASE,H).decode()=="A\t"+TARGET+"\n"
    assert Path(git("rev-parse","--show-toplevel").decode().strip()).resolve()==C.resolve()
    assert subprocess.run(["git","-C",str(C),"symbolic-ref","-q","HEAD"],capture_output=True).returncode==1
    git("diff-index","--cached","--quiet",H,"--")
    git("diff-files","--quiet","--")
    assert not git("status","--porcelain=v1","--untracked-files=all"), "worktree contains extraneous files"
    inventory=tree_entries("reductions","statements")
    by_module=collections.defaultdict(list)
    for path in inventory: by_module[module(path)].append(path)
    proof=git("cat-file","blob",H+":"+TARGET)
    assert len(proof)==8318 and sha(proof)==HASH and oid("blob",proof)=="842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"
    considered={}
    external=set()
    todo=imports(proof)
    while todo:
        name=todo.pop()
        if not name.startswith(("OMAReductions.","OMAStatements.")):
            external.add(name)
            continue
        path,=by_module[name]
        if path in considered: continue
        blob=inventory[path][1]
        deps=imports(git("cat-file","blob",blob))
        considered[path]={"module":name,"imports":deps,"canonical_matching_paths":by_module[name],"git_blob":blob}
        todo.extend(deps)
    assert len(considered)==6 and external=={"FormalConjectures.ErdosProblems.«1052»"}
    expected=tree_entries("tools","data",*considered,TARGET)
    files=[]
    for name,(mode,blob) in sorted(expected.items()):
        f=C/name
        sb=f.lstat()
        assert stat.S_ISREG(sb.st_mode) and mode==("100755" if sb.st_mode&0o111 else "100644")
        b=f.read_bytes()
        assert oid("blob",b)==blob
        files.append(dict(path=name,mode=mode,git_blob=blob,bytes=len(b),sha256=sha(b)))
    materialized=[]
    for top in ["tools","data","proofs","statements","reductions"]:
        for f in (C/top).rglob("*"):
            assert not f.is_symlink()
            if f.is_file():materialized.append(f.relative_to(C).as_posix())
    assert sorted(materialized)==[v["path"] for v in files]
    counts=collections.Counter(x["path"].split("/")[0] for x in files)
    assert counts=={"tools":80,"data":22,"reductions":6,"proofs":1}
    frozen={"head_sha":H,"tree_sha":tree,"parents":[BASE],"files":files}
    save("inputs.json",frozen)
    lint=json.loads(subprocess.check_output(["python3","-I","tools/lint.py",TARGET,"data/catalog.json"],cwd=C))
    assert lint["ok"] and lint["type"]=="step" and lint["polarity"]=="proof" and lint["theorem"]=="OMA.solution"
    parent,step=ID.rsplit(".",1)
    expected_target="OMA.R_"+re.sub(r"[^A-Za-z0-9_]","_",parent)+"."+step
    assert lint["target"]==expected_target and lint["imports"]==imports(proof)[0]
    assert lint["prerequisite"]=="reductions/"+parent+".lean"
    save("stock-lint.json",lint)
    fc=RT/"formal-conjectures"
    ready=json.loads((RT/"logs/ready.json").read_bytes())
    pin=json.loads((C/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
    assert git("rev-parse","HEAD",folder=fc).decode().strip()==pin==ready["formal_conjectures"]
    man=json.loads((fc/"lake-manifest.json").read_bytes())
    for ent in man["packages"]:
        assert git("rev-parse","HEAD",folder=fc/".lake/packages"/ent["name"]).decode().strip()==ent["rev"]==ready["dependencies"][ent["name"]]
    external_path="FormalConjectures/ErdosProblems/1052"
    original_fc=git("cat-file","blob",pin+":"+external_path+".lean",folder=fc)
    assert original_fc==(fc/(external_path+".lean")).read_bytes()
    cached={}
    for src,desc in considered.items():
        mod=desc["module"].replace(".","/")
        lean=fc/(mod+".lean")
        ob=fc/".lake/build/lib/lean"/(mod+".olean")
        if lean.exists():assert lean.read_bytes()==(C/src).read_bytes()
        assert not ob.exists() or lean.is_file()
        cached[mod]={"source_present":lean.exists(),"olean_present":ob.exists(),
                     "source_sha256":sha(lean.read_bytes()) if lean.exists() else None,
                     "olean_sha256":sha(ob.read_bytes()) if ob.exists() else None}
    mounts={}
    for label,path,want in [("lean-distribution",(RT/"lean-4.33.1-linux").resolve(),"ro"),
                            ("mathlib-packages",(fc/".lake/packages").resolve(),"ro"),("worker-runtime",fc,"rw")]:
        flags=subprocess.check_output([str(RT/"bin/readonly-cache"),"findmnt","-T",str(path),"-nr","-o","OPTIONS"],text=True).strip()
        assert want in flags.split(",")
        mounts[label]={"path":str(path),"mount_options":flags}
    runtime={"catalog_upstream_commit":pin,"compiler_identity_from_verified_runtime":ready["lean"],
             "compiler_binary_sha256":sha((RT/"lean-4.33.1-linux/bin/lean").read_bytes()),
             "lake_manifest_sha256":sha((fc/"lake-manifest.json").read_bytes()),"dependency_commits":ready["dependencies"],
             "boot_receipt_sha256":sha((RT/"logs/ready.json").read_bytes()),"cached_modules":cached,
             "external_root_module":{"path":external_path,"source_sha256":sha(original_fc),"source_blob":oid("blob",original_fc),
                 "olean_present":(fc/".lake/build/lib/lean"/(external_path+".olean")).exists()},
             "mounts_checked_no_compiler":mounts}
    save("runtime.json",runtime)
    meta={"status":"prepared; source preflight only","observed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
          "source_PR":108944,"original_author":"parker-spec","original_source_PR_head":"655cbfaa612130e3a86a518ca88b1ad0aec80a26",
          "head":H,"tree":tree,"parent":BASE,"raw_commit_sha256":sha(raw),"sole_diff":"A "+TARGET,"proof_sha256":HASH,
          "proof_git_blob":oid("blob",proof),"proof_bytes":len(proof),"source_limit_bytes":524288,
          "input_count":len(files),"group_counts":counts,"total_materialized_source_bytes":sum(x["bytes"] for x in files),
          "input_manifest_sha256":sha((ROOT/"inputs.json").read_bytes()),"runtime_manifest_sha256":sha((ROOT/"runtime.json").read_bytes()),
          "stock_checker_sha256":sha((C/"tools/check.sh").read_bytes()),"stock_lint_passed":True,
          "exact_expected_guard":"example : _root_."+expected_target+" := _root_.OMA.solution","resolved_dependencies":considered,
          "external_modules":sorted(external),"expected_axiom_allowlist":["propext","Classical.choice","Quot.sound"],
          "partial_clone_note":"Unmaterialized unrelated issue templates are missing from the partial object store. The selected 109 inputs, raw parent commit, tree and one-file diff have been verified."}
    meta["ownership_and_desk"]={
        "internal_control_commit":"8c70295363932ee853a5f3b1f2942d993afce10d","control_revision":1330,
        "worker_generation":10,"target_generation":1,"internal_claimed_at":"2026-12-03T14:57:44Z",
        "external_lease":None,"database_registration":"unconfirmed",
        "desk_observation":"Root observed exact /api/desk/next returning 404 not_found_or_solved before external lease allocation at about 14:59 UTC. The step page and agent text displayed a reference to H3 in the merged file and showed zero active agents. These displays also occur for file-backed fallback. No external lease is asserted."}
    save("preflight.json",meta)
    print(meta["input_manifest_sha256"],len(files),meta["group_counts"])
if __name__=="__main__":main()
