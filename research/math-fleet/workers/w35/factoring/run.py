#!/usr/bin/env python3
"""Read-only, reproducible GMP-ECM batch with independent factor verification.

Computational factor search only. This script does not certify a Lean theorem,
publish a result, update a claim, or write to a remote repository.
"""
import argparse
import hashlib
import json
import math
import os
import platform
import re
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

SOURCE_URL = "https://members.loria.fr/pzimmermann/records/ecm/ecm-7.0.4.tar.gz"
SOURCE_SHA256 = "0cf7b3eee8462cc6f98b418b47630e1eb6b3f4f8c3fc1fb005b08e2a1811ba43"
ALLOWED_IDS = {f"q{q}-{p}" for q in (7321,7561,7817,7841,9497) for p in ("L","M")}
FACTOR_PATTERN = re.compile(rb"Factor found[^\n:]*:\s*(\d+)")


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    temporary = path.with_name(path.name+".tmp")
    temporary.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    temporary.replace(path)


def check_input(entry, inputs_root):
    ident, q, part = entry["id"], entry["q"], entry["part"]
    assert ident in ALLOWED_IDS and ident == f"q{q}-{part}"
    assert entry["input_path"] == f"inputs/{ident}.txt"
    raw = (inputs_root/f"{ident}.txt").read_bytes()
    assert digest(raw) == entry["input_sha256"]
    assert re.fullmatch(rb"[1-9][0-9]*\n", raw)
    n = int(raw)
    assert n > 1 and len(str(n)) == entry["digits"]
    original = (1<<q) + (-1 if part=="L" else 1)*(1<<((q+1)//2)) + 1
    assert all(f in (5,470461) for f in entry["removed_factors"])
    assert original == n*math.prod(entry["removed_factors"])
    assert pow(2,2*q,n) == n-1
    return raw, n


def checked_factor(q, n, d):
    assert d>1 and n%d == 0, "Factoring program reported a non-divisor"
    assert pow(2,2*q,d) == d-1, "Returned divisor failed independent modular verification"
    return {"decimal":str(d),"digits":len(str(d)),"proper_factor":d<n,
            "divides_exact_input":True,"divides_power_plus_one":True,
            "mod3":d%3,"mod5":d%5,"primality_certified":False,
            "direct_exclusion_witness":d%3==2 and d%5!=0}


def logged_command(command, cwd, logs, name, timeout, env=None, input_bytes=None):
    logs.mkdir(parents=True,exist_ok=True)
    row = {"command":command,"cwd":str(cwd),"started_at":utc(),
           "timeout_seconds":timeout,"stdout":name+".stdout","stderr":name+".stderr"}
    if input_bytes is not None:
        row["stdin_sha256"] = digest(input_bytes)
    write_json(logs/(name+".command.json"),row)
    started=time.monotonic()
    with (logs/(name+".stdout")).open("wb") as out, (logs/(name+".stderr")).open("wb") as err:
        try:
            result=subprocess.run(command,cwd=cwd,env=env,input=input_bytes,
                                  stdout=out,stderr=err,timeout=timeout)
            row.update(exit_code=result.returncode,timed_out=False)
        except subprocess.TimeoutExpired:
            row.update(exit_code=None,timed_out=True)
    row.update(finished_at=utc(),seconds=time.monotonic()-started)
    write_json(logs/(name+".command.json"),row)
    return row


def run(args, manifest, inputs_root):
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    began=time.monotonic()
    settings=manifest["settings"]
    deadline=began+settings["total_budget_seconds"]
    summary={"scope":manifest["scope"],"batch_id":manifest["batch_id"],
             "entry_id":args.entry,"target_id":manifest["target_id"],
             "status":"STARTING","started_at":utc(),"curves":[],
             "verified_factors":[],"formal_theorem_verified":False,
             "environment":{"repository":os.getenv("GITHUB_REPOSITORY"),
                "ref":os.getenv("GITHUB_REF"),"commit":os.getenv("GITHUB_SHA"),
                "run_id":os.getenv("GITHUB_RUN_ID"),"run_attempt":os.getenv("GITHUB_RUN_ATTEMPT"),
                "python":sys.version,"platform":platform.platform()},
             "manifest_sha256":digest(args.manifest.read_bytes()),
             "script_sha256":digest(Path(__file__).read_bytes())}
    write_json(out/"summary.json",summary)
    exit_code=1
    try:
        assert os.getenv("GITHUB_REPOSITORY")==manifest["repository"]=="tharunekam/math-work"
        assert os.getenv("GITHUB_REF")=="refs/heads/"+manifest["branch"]=="refs/heads/research/math-fleet/w35"
        assert manifest["source"]["url"]==SOURCE_URL
        assert manifest["source"]["sha256"]==SOURCE_SHA256
        entry=next(e for e in manifest["inputs"] if e["id"]==args.entry)
        raw,n=check_input(entry,inputs_root)
        q=entry["q"]
        summary["input"]={**entry,"arithmetic_verified":True}
        (out/"input.txt").write_bytes(raw)
        (out/"manifest.json").write_bytes(args.manifest.read_bytes())
        (out/"run.py").write_bytes(Path(__file__).read_bytes())
        build=args.build_root.resolve()
        build.mkdir(parents=True,exist_ok=True)
        archive=build/"ecm-7.0.4.tar.gz"
        download_started=utc()
        with urllib.request.urlopen(SOURCE_URL,timeout=60) as response:
            archive.write_bytes(response.read())
        actual=digest(archive.read_bytes())
        write_json(out/"source.json",{"url":SOURCE_URL,"expected_sha256":SOURCE_SHA256,
                   "actual_sha256":actual,"bytes":archive.stat().st_size,
                   "download_started_at":download_started,"download_finished_at":utc()})
        assert actual==SOURCE_SHA256,"Official archive hash mismatch"
        with tarfile.open(archive) as bundle:
            bundle.extractall(build/"src",filter="data")
        source=build/"src/ecm-7.0.4"
        prefix=build/"install"
        env=dict(os.environ)
        env["TMPDIR"]=str(build/"tmp")
        Path(env["TMPDIR"]).mkdir(exist_ok=True)
        commands=[["./configure","--prefix="+str(prefix),"--disable-shared","--disable-asm-redc"],
                  ["make","-j2"],["make","install"]]
        summary["build"]=[]
        for index,command in enumerate(commands,1):
            result=logged_command(command,source,out/"build",f"step-{index}",
                                  min(300,max(1,int(deadline-time.monotonic()))),env=env)
            summary["build"].append(result)
            write_json(out/"summary.json",summary)
            assert result["exit_code"]==0,"Build command did not succeed"
        exe=prefix/"bin/ecm"
        summary["binary_sha256"]=digest(exe.read_bytes())
        cfg=logged_command([str(exe),"-printconfig"],build,out/"build","printconfig",30,env=env)
        assert cfg["exit_code"]==0
        # Positive control on the actual numerical family, independent of this
        # matrix input: the known q=7841 factor must be recovered and verified.
        control_q=7841
        control_n=(1<<control_q)-(1<<((control_q+1)//2))+1
        control_cmd=[str(exe),"-pm1","-x0","3","-go",str(4*control_q),"100","1000"]
        control=logged_command(control_cmd,build,out/"build","positive-control",30,
                               env=env,input_bytes=(str(control_n)+"\n").encode())
        control_factors=[int(x) for x in FACTOR_PATTERN.findall((out/"build/positive-control.stdout").read_bytes())]
        assert any(1<d<control_n and d%470461==0 for d in control_factors)
        for d in control_factors:
            checked_factor(control_q,control_n,d)
        summary["positive_control"]={**control,"expected_factor":470461,
                                     "reported_factors":[str(x) for x in control_factors],"verified":True}
        summary["status"]="RUNNING"
        write_json(out/"summary.json",summary)
        had_error=False
        for sigma in range(settings["sigma_start"],settings["sigma_start"]+settings["curves"]):
            remaining=int(deadline-time.monotonic())-10
            if remaining<=0:
                had_error=True
                summary["stopped_reason"]="Total compute time budget reached"
                break
            command=[str(exe),"-maxmem",str(settings["max_memory_mb"]),"-sigma",str(sigma),
                     str(settings["B1"]),str(settings["B2"])]
            label=f"sigma-{sigma}"
            row=logged_command(command,build,out/"curves",label,
                               min(settings["curve_timeout_seconds"],remaining),env=env,input_bytes=raw)
            row["sigma"]=sigma
            row["binary_sha256"]=summary["binary_sha256"]
            row["verified_factors"]=[]
            for decimal in FACTOR_PATTERN.findall((out/"curves"/(label+".stdout")).read_bytes()):
                factor=checked_factor(q,n,int(decimal))
                row["verified_factors"].append(factor)
                if factor["proper_factor"]:
                    summary["verified_factors"].append({"sigma":sigma,**factor})
            row["status"]=("TIMEOUT" if row["timed_out"] else
                           "VERIFIED_FACTOR" if row["verified_factors"] else
                           "COMPLETED_NO_FACTOR" if row["exit_code"]==0 else "RUNTIME_ERROR")
            had_error |= row["status"] in ("TIMEOUT","RUNTIME_ERROR")
            summary["curves"].append(row)
            write_json(out/"curves"/(label+".result.json"),row)
            write_json(out/"summary.json",summary)
            print(json.dumps({"entry":args.entry,"sigma":sigma,"status":row["status"],
                              "seconds":row["seconds"],"factors":row["verified_factors"]}),flush=True)
        summary["status"]=("INCOMPLETE_SEARCH" if had_error else
                           "VERIFIED_FACTORS_FOUND" if summary["verified_factors"] else
                           "BOUNDED_SEARCH_COMPLETE_NO_FACTOR")
        exit_code=1 if had_error else 0
    except Exception as error:
        summary["status"]="ERROR"
        summary["error"]=f"{type(error).__name__}: {error}"
        (out/"error.txt").write_text(traceback.format_exc())
    finally:
        summary["finished_at"]=utc()
        summary["seconds"]=time.monotonic()-began
        summary["exit_code"]=exit_code
        write_json(out/"summary.json",summary)
        hashes=[digest(p.read_bytes())+"  "+p.relative_to(out).as_posix()
                for p in sorted(out.rglob("*")) if p.is_file() and p.name!="SHA256SUMS"]
        (out/"SHA256SUMS").write_text("\n".join(hashes)+"\n")
    return exit_code


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--manifest",required=True,type=Path)
    parser.add_argument("--inputs-root",type=Path)
    parser.add_argument("--entry",choices=sorted(ALLOWED_IDS))
    parser.add_argument("--output",type=Path)
    parser.add_argument("--build-root",type=Path)
    parser.add_argument("--validate-all",action="store_true")
    args=parser.parse_args()
    manifest=json.loads(args.manifest.read_text())
    inputs_root=args.inputs_root or args.manifest.parent/"inputs"
    assert set(x["id"] for x in manifest["inputs"])==ALLOWED_IDS
    assert len(manifest["inputs"])==10
    if args.validate_all:
        for entry in manifest["inputs"]:
            check_input(entry,inputs_root)
        print(json.dumps({"validated_inputs":10,"ids":sorted(ALLOWED_IDS),
                          "manifest_sha256":digest(args.manifest.read_bytes())}))
        return 0
    if not all((args.entry,args.output,args.build_root)):
        parser.error("--entry, --output and --build-root are required for a run")
    return run(args,manifest,inputs_root)


if __name__=="__main__":
    raise SystemExit(main())
