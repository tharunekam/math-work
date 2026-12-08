"""Resume all verified W113 groups whose prerequisite reductions have landed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

from publication import bind_requirements, submit

def read(path):
    return json.loads(path.read_bytes())

def main(directory):
    folder=Path(directory).resolve()
    manifest=read(folder/"verified-manifest.json")
    plan=read(folder/"batch-plan.json");src=folder/"upstream-files"
    if not manifest["full_H1"]["verified"] or plan["checked_base"]!=manifest["upstream_base"]:
        raise ValueError("Missing the registered complete theorem")
    files=manifest["official_files"]
    all_reports=manifest["tested_paths"]
    if set(files)!=set(all_reports) or any(all_reports[t]["sha256"]!=v for t,v in files.items()):
        raise ValueError("Incomplete source/verdict map")
    reports={}
    for part in plan["batches"]:
        label=part["id"];packet=folder/"batches"/label
        if not all(reports.get(k,{}).get("status") in {"MERGED","ALREADY_UPSTREAM","CLOSED_REVIEW"} for k in part["after"]):
            reports[label]={"status":"WAITING_FOR_PREREQUISITES","after":part["after"]}; continue
        paths=part["paths"];selected={t:files[t] for t in paths}
        if read(packet/"files.json")!={t:all_reports[t] for t in paths}: raise ValueError("Changed batch receipts")
        requirements=bind_requirements(part,files,src)
        if read(packet/"required-blobs.json")!=requirements: raise ValueError("Changed batch prerequisite evidence")
        result=submit({"upstream":manifest["upstream_base"],"files":selected,"required_blobs":requirements},
                      src,(packet/"PR-title.txt").read_text().strip(),packet/"PR-body.md",part["branch"])
        reports[label]=result
    print(json.dumps(reports,indent=2))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("delivery_directory")
    main(parser.parse_args().delivery_directory)
