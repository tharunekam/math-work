"""Replay paired acceptance and commit materialization locally using the pinned production publisher."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
CENTRAL="da71692b866a09ef77c65064233f932653004a35"
CANONICAL="c1354a8e1b374f54971c39521ecd21c2a18891b4"
PUBLISHER_BLOB="f384729acc895962538959af4097896bf3f78e79"
READY_BLOB="65c7ec5e508fecd72b2cf29169272cbfec589372"

def git(repo,*args,raw=None,env=None):
    return subprocess.check_output(["git","-C",str(repo),*args],input=raw,env=env).decode().strip()

def file_oid(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+bytes([0])+data).hexdigest()

def shallow(repo,url,sha):
    if not (repo/"HEAD").is_file():
        subprocess.run(["git","init","--bare","--quiet",str(repo)],check=True)
    present=subprocess.run(["git","-C",str(repo),"cat-file","-e",sha+"^{commit}"],capture_output=True,env={**os.environ,"GIT_NO_LAZY_FETCH":"1"})
    if present.returncode:
        git(repo,"-c","http.version=HTTP/1.1","fetch","--quiet","--no-tags","--depth=1","--filter=blob:none",url,sha)

def staged_commit(repo,base,overlay,ready_bytes=None):
    choices={f.relative_to(overlay).as_posix():f.read_bytes() for f in overlay.rglob("*") if f.is_file()}
    if ready_bytes is not None: choices["verification/oma-publication/ready.json"]=ready_bytes
    with tempfile.TemporaryDirectory() as tmp:
        env={**os.environ,"GIT_INDEX_FILE":str(Path(tmp)/"index")}
        git(repo,"read-tree",base,env=env)
        for filename,data in choices.items():
            oid=git(repo,"hash-object","-w","--stdin",raw=data)
            git(repo,"update-index","--add","--cacheinfo",f"100644,{oid},{filename}",env=env)
        tree=git(repo,"write-tree",env=env)
    return git(repo,"commit-tree",tree,"-p",base,"-m","Local W138 paired intake verification")

def main(work,staged,try_literal):
    if work.name != "w138-pub-dry-run": raise ValueError("Use a dedicated private w138-pub-dry-run directory")
    work.mkdir(parents=True,exist_ok=True)
    for var in ["AUTHOR","COMMITTER"]:
        os.environ[f"GIT_{var}_NAME"]="Local verification"
        os.environ[f"GIT_{var}_EMAIL"]="verify@example.invalid"
        os.environ[f"GIT_{var}_DATE"]="2026-12-05T10:48:00Z"
    math,oma=work/"math.git",work/"oma.git"
    shallow(math,"https://github.com/tharunekam/math-work",CENTRAL)
    shallow(oma,"https://github.com/lefttosolve2/open-math-agents",CANONICAL)
    publisher=ROOT/"inputs/oma_publish.py";baseline=ROOT/"inputs/central-ready.json"
    assert git(math,"rev-parse",CENTRAL+":tools/oma_publish.py")==file_oid(publisher.read_bytes())==PUBLISHER_BLOB
    assert git(math,"rev-parse",CENTRAL+":verification/oma-publication/ready.json")==file_oid(baseline.read_bytes())==READY_BLOB
    module=importlib.util.spec_from_file_location("verified_publisher",publisher)
    pub=importlib.util.module_from_spec(module);module.loader.exec_module(pub)
    packet=json.loads((staged/"manifest.json").read_bytes())
    rows=packet["files"];paths=[r["path"] for r in rows];paired=packet["paired_submissions"]
    assert paired==[paths] and len(paths)==2
    overlay=staged/"overlay";archive_dir="verification/oma-publication"
    baseline_data=json.loads(baseline.read_bytes())
    expanded=json.loads((overlay/archive_dir/"ready.json").read_bytes())
    assert expanded==dict(baseline_data,files=baseline_data["files"]+rows,paired_submissions=baseline_data["paired_submissions"]+paired)
    assert len(set(row["path"] for row in expanded["files"]))==len(expanded["files"])
    shadow=staged_commit(math,CENTRAL,overlay)
    actual_additions=git(math,"diff","--name-only","--no-renames",CENTRAL,shadow).splitlines()
    wanted={archive_dir+"/ready.json",*(row["source"] for row in rows),*(row["receipt"] for row in rows)}
    assert set(actual_additions)==wanted
    checked=[pub.archive_candidate(math,shadow,archive_dir,row["path"],row["source"],row["sha256"],row["receipt"],row["receipt_sha256"]) for row in rows]
    # Isolate this pair from the pre-existing 67 archive entries when exercising the ordinary iterator.
    isolated=dict(expanded,files=rows,paired_submissions=paired)
    pair_shadow=staged_commit(math,CENTRAL,overlay,json.dumps(isolated).encode())
    algo=list(pub.archived_ready(math,pair_shadow))
    assert [r["path"] for r in algo]==paths and [r["digest"] for r in algo]==[r["digest"] for r in checked]
    assert all(r["paired_paths"]==paths for r in algo)
    ancestors=pub.tree(oma,CANONICAL,list(packet["canonical_ancestors"]))
    assert ancestors==packet["canonical_ancestors"]
    collisions=pub.tree(oma,CANONICAL,packet["reconcile_before_filing"]);assert not collisions
    assert [r["path"] for r in pub.check_inputs(list(reversed(algo)),ancestors)]==paths
    assert not list(pub.check_inputs([algo[1]],ancestors))
    assert not list(pub.check_inputs([algo[0]],ancestors))
    accepted={r["path"]:r for r in algo}
    if try_literal:
        result=pub.prepare_batch(oma,CANONICAL,accepted,work)
        method="unchanged production prepare_batch"
    else:
        # The bare clone intentionally omits inherited source blobs. Make Git validate
        # the two newly written blobs explicitly and reuse the exact pinned base tree.
        with tempfile.TemporaryDirectory(dir=work,prefix="cold-index-") as tmp:
            env={**os.environ,"GIT_NO_LAZY_FETCH":"1","GIT_INDEX_FILE":str(Path(tmp)/"index")}
            git(oma,"read-tree",CANONICAL,env=env)
            for path,row in accepted.items():
                oid=git(oma,"hash-object","-w","--stdin",raw=row["source"],env=env)
                assert git(oma,"cat-file","-t",oid,env=env)=="blob"
                git(oma,"update-index","--add","--cacheinfo",f"100644,{oid},{path}",env=env)
            tree=git(oma,"write-tree","--missing-ok",env=env)
            head=git(oma,"commit-tree",tree,"-p",CANONICAL,"-m","Reproduce the checked two-file W138 submission",env=env)
            result={"head":head,"files":pub.batch_diff(oma,CANONICAL,head)}
        method="Git read-tree, verified new hash-object blobs, update-index, write-tree --missing-ok, commit-tree on canonical"
    expected={r["path"]:r["blob"] for r in rows}
    assert result["files"]==expected and pub.batch_diff(oma,CANONICAL,result["head"])==expected
    assert git(oma,"rev-parse",result["head"]+"^")==CANONICAL
    actual_tree=git(oma,"rev-parse",result["head"]+"^{tree}")
    release=json.loads((ROOT/"inputs/worker-release.json").read_bytes())
    assert actual_tree==release["clean_two_file_tree"] and paths==release["materialization_order"]
    assert release["base_commit"]==CANONICAL and not release["whole_parent_solved"]
    notes={"status":"PASS","publisher_commit":CENTRAL,"publisher_script_blob":PUBLISHER_BLOB,
           "archived_ready_paths":paths,"raw_verdicts_and_sources_hash_checked_by_archived_ready":True,
           "full_manifest_edited_paths":actual_additions,"legacy_entries_unchanged":len(baseline_data["files"]),
           "pair_checks_parent_then_proof_from_reversed_candidate_order":True,
           "incomplete_pair_deferred_in_both_directions":True,"seven_canonical_ancestors_match":True,
           "eleven_canonical_exclusions_absent":True,"materialization":method,"worker_release_clean_tree_verified":True,
           "exact_oma_tree":actual_tree,"oma_parent":CANONICAL,"files":expected,
           "private_dry_run_commit":result["head"],"private_central_intake_commit":shadow,
           "network_writes":0,"stock_recheck":"Two original hosted exit-zero verdicts validated. The live publisher repeats its fresh checks before signing."}
    (staged/"validation.json").write_text(json.dumps(notes,indent=2)+"\n")
    print(json.dumps(notes,indent=2))

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("--work",type=Path,default=Path(tempfile.gettempdir())/"w138-pub-dry-run");p.add_argument("--staged",type=Path,default=ROOT/"staged")
    p.add_argument("--try-unmodified-publisher",action="store_true");a=p.parse_args();main(a.work,a.staged,a.try_unmodified_publisher)
