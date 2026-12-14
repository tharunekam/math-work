#!/usr/bin/env python3
"""Materialize the frozen full-d2 source, with original process streams."""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bundles import (validate_plan,github_identity,require,require_binding,read_json,binding,file_at,HARNESS)
from common import Recorder,write_json

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("repository","plan","output"):p.add_argument("--"+name,required=True,type=Path)
    a=p.parse_args(); repo=a.repository.resolve(); identity=github_identity()
    plan_path=a.plan.resolve();plan=validate_plan(read_json(plan_path));rec=Recorder(a.output)
    (rec.root/"plan.json").write_bytes(plan_path.read_bytes())
    (rec.root/"control").mkdir()
    controls=plan["source_materialization"]
    for key,name in (("request","request.json"),("commit_payload","commit-payload.txt"),("materializer","materialize.py")):
        src=file_at(repo,controls[key]["path"]);require_binding(src,controls[key])
        shutil.copyfile(src,rec.root/"control"/name)
    result={"status":"running","identity":identity,"plan":binding(plan_path),"Lean_acceptance":False}
    try:
        rec.run("materialize-exact-source",["python3","-I",str(repo/controls["materializer"]["path"]),"materialize",
            "--repository",str(repo),"--request",str(repo/controls["request"]["path"]),
            "--output",str(rec.root/"materialization.json"),"--write"],cwd=Path(identity["workspace"]),timeout=600)
        report=read_json(rec.root/"materialization.json")
        require(report["derived_commit"]==plan["source_commit"] and report["derived_tree"]==plan["source_tree"],
                "Materialized source differs")
        result.update(status="materialized",materialization=binding(rec.root/"materialization.json"))
    except Exception as exc:
        result.update(status="failed",error=type(exc).__name__+": "+str(exc))
    finally:
        write_json(rec.root/"result.json",result);rec.index()
    if result["status"]!="materialized":raise SystemExit(result["error"])
    print(json.dumps(result,sort_keys=True))

if __name__=="__main__":main()

