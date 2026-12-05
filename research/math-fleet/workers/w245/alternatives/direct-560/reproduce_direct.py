#!/usr/bin/env python3
"""Reproduce W245's direct 560-sign H2 source, static gate and independent LRAT check.

python3 reproduce_direct.py --checkout /path/to/math-work --output /new/output
The default manifest is DIRECT_INPUTS.json beside this script. Only public, hash-pinned
input blobs are read. --git-dir can name additional local repositories or bare caches.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def git_id(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def invoke(args, **kwargs):
    return subprocess.run(list(map(str,args)),capture_output=True,check=True,**kwargs)


def from_git(repo,sha):
    proc=subprocess.run(["git","-C",str(repo),"cat-file","blob",sha],
                        capture_output=True,env=dict(os.environ,GIT_NO_LAZY_FETCH="1"))
    if proc.returncode:
        return None
    if git_id(proc.stdout)!=sha:
        raise ValueError("wrong Git object bytes for "+sha)
    return proc.stdout


def collect(manifest,work,caches):
    material={}
    missing={}
    for entry in manifest["inputs"]:
        sha=entry["blob"]
        if sha in material:
            continue
        for repo in caches:
            data=from_git(repo,sha)
            if data is not None:
                material[sha]=data
                break
        else:
            missing.setdefault(entry["repository"],[]).append(sha)
    if missing:
        incoming=work/"objects.git"
        invoke(["git","init","--quiet","--bare",incoming])
        for repository,oids in missing.items():
            remote="https://github.com/"+repository+".git"
            invoke(["git","-C",incoming,"-c","protocol.version=2","fetch","--quiet",
                    "--no-tags","--filter=tree:0","--depth=1",remote,*dict.fromkeys(oids)])
            for sha in oids:
                data=from_git(incoming,sha)
                if data is None: raise ValueError("missing fetched blob "+sha)
                material[sha]=data
    for entry in manifest["inputs"]:
        data=material[entry["blob"]]
        if "sha256" in entry and digest(data)!=entry["sha256"]:
            raise ValueError("secondary digest failed for "+entry["path"])
        if "bytes" in entry and len(data)!=entry["bytes"]:
            raise ValueError("size check failed for "+entry["path"])
        dest=work/entry["path"]
        if not dest.resolve().is_relative_to(work.resolve()):
            raise ValueError("invalid relative input path")
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)


def main():
    parse=argparse.ArgumentParser(description=__doc__)
    parse.add_argument("--checkout",type=Path,default=Path.cwd())
    parse.add_argument("--git-dir",type=Path,action="append",default=[])
    parse.add_argument("--manifest",type=Path,default=Path(__file__).with_name("DIRECT_INPUTS.json"))
    parse.add_argument("--output",type=Path,required=True)
    parse.add_argument("--temp-root",type=Path,help="parent directory for the isolated temporary tree")
    parse.add_argument("--cc",default="cc")
    args=parse.parse_args()
    args.output=args.output.resolve()
    if args.output.exists() and any(args.output.iterdir()):
        parse.error("output folder must be new or empty")
    manifest=json.loads(args.manifest.read_bytes())
    expected=manifest["expected"]
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1")
    env.pop("PYTHONPATH",None)
    with TemporaryDirectory(dir=args.temp_root) as tmp:
        root=Path(tmp).resolve()
        collect(manifest,root,[args.checkout,*args.git_dir])
        solver=root/"solver"
        cmd=[args.cc,"-O2","-o",solver/"lrat-check",solver/"lrat-check.c"]
        invoke(cmd,env=env)
        case_check="""import sys;from pathlib import Path;from partition_h2 import validate_parent
validate_parent(Path(sys.argv[1]))
"""
        parent=next((root/"official/reductions").glob("*.lean"))
        invoke([sys.executable,"-c",case_check,parent],cwd=root/"render",env=env)
        proof=root/"official/proofs"/(manifest["target"]+".lean")
        proof.parent.mkdir()
        gen=invoke([sys.executable,solver/"render_direct_ef.py","--group","16",
                "--output",proof,"--receipt",root/"generation.json"],cwd=solver,env=env)
        payload=proof.read_bytes()
        if (len(payload),digest(payload),git_id(payload))!=(
            expected["source_bytes"],expected["source_sha256"],expected["source_blob"]):
            raise ValueError("generated Lean source differs from the archived source")
        lint=invoke([sys.executable,"-I","tools/lint.py","proofs/"+proof.name,"data/catalog.json"],
                    cwd=root/"official",env=env)
        gate=json.loads(lint.stdout)
        if not gate["ok"] or gate["errors"] or gate["problem"]!=manifest["target"] or gate["theorem"]!="OMA.solution":
            raise ValueError("canonical linter did not accept the intended registered theorem")
        (root/"direct-ef-lint").mkdir()
        (root/"direct-ef-lint/lint.json").write_bytes(lint.stdout)
        result=root/"independent-replay.json"
        invoke([sys.executable,solver/"verify_direct_ef.py",proof,result],cwd=solver,env=env)
        receipt=json.loads(result.read_text())
        checks={"cnf_sha256":expected["cnf_sha256"],"independently_renumbered_lrat_sha256":expected["decoded_lrat_sha256"],
                "actual_candidate_scans":expected["checks"],"exact_reference_count":expected["references"],
                "checker_exit":0,"source_sha256":expected["source_sha256"]}
        if not all(receipt[key]==value for key,value in checks.items()) or "c VERIFIED" not in receipt["checker_stdout"].splitlines():
            raise ValueError("numeric replay disagreed with the archived direct refutation")
        args.output.mkdir(parents=True,exist_ok=True)
        dest=args.output/"proofs"/proof.name
        dest.parent.mkdir()
        shutil.copyfile(proof,dest)
        (args.output/"lint.json").write_bytes(lint.stdout)
        shutil.copyfile(root/"generation.json",args.output/"generation.json")
        shutil.copyfile(result,args.output/"independent-replay.json")
        completed={"inputs":len(manifest["inputs"]),"manifest_sha256":digest(args.manifest.read_bytes()),
                   "source_blob":git_id(payload),"source_sha256":digest(payload),"source_bytes":len(payload),
                   "linter_exit":lint.returncode,"reconstructed_lrat_sha256":receipt["independently_renumbered_lrat_sha256"],
                   "c_checker_exit":receipt["checker_exit"],"checker_stdout":receipt["checker_stdout"],
                   "compiler":invoke([args.cc,"--version"]).stdout.decode().splitlines()[0],
                   "c_checker_sha256":receipt["checker_sha256"],"python":sys.version.split()[0],
                   "scope":"Regeneration, canonical static lint and independent positive-LRAT replay"}
        print(json.dumps(completed,sort_keys=True))
        (args.output/"reproduction.json").write_text(json.dumps(completed,indent=2)+"\n")

if __name__=="__main__":
    main()
