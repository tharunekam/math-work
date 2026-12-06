"""Confirm that the successful original Lean outputs cover the exact fourteen standard declarations."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile

from runpy import run_path

verify = run_path(str(Path(__file__).with_name("named_audit.py")))["verify"]


def main():
    manifest = json.loads(Path(sys.argv[1]).read_bytes())
    r = "repos/tharunekam/math-work/actions/artifacts/"
    rows = []
    out = Path("named-receipts")
    out.mkdir()
    for entry in manifest:
        meta = json.loads(subprocess.check_output(["gh", "api", r + str(entry["artifact"])]))
        if (meta["workflow_run"]["id"], meta["workflow_run"]["head_sha"], meta["digest"]) != (
                entry["run"], entry["head"], entry["digest"]):
            raise ValueError("original artifact metadata differs")
        packet = subprocess.check_output(["gh","api",r + str(entry["artifact"]) + "/zip"])
        if len(packet)!=entry["bytes"] or "sha256:"+sha256(packet).hexdigest()!=entry["digest"]:
            raise ValueError("original ZIP size or digest differs")
        with ZipFile(BytesIO(packet)) as z:
            if z.testzip() is not None:
                raise ValueError("corrupt original ZIP")
            runtime = json.loads(z.read("runtime.json"))
            if (runtime["source"],runtime["cutoff"]) != (entry["head"],entry["cutoff"]):
                raise ValueError("original runtime source differs")
            modules = z.read("sources/modules.txt").decode().splitlines()
            commands = json.loads(z.read("commands.json"))
            result = verify(entry["cutoff"], modules, commands, json.loads(z.read("success.json")),
                            lambda m: z.read("sources/"+m+".lean"), lambda m: z.read(m+".log").decode())
            js = json.loads(z.read("bigint.json"))
            if (len(modules),js["Y"],js["proof"]["leaves"]) != (entry["modules"],entry["Y"],entry["leaves"]):
                raise ValueError("mathematical scope differs")
            result.update(source=entry,lean=runtime["lean"],mathlib=runtime["mathlib"],formal=runtime["formal"])
            rows.append(result)
            (out / (str(entry["cutoff"])+".json")).write_text(json.dumps(result,indent=2)+"\n")
            print(json.dumps(result),flush=True)
    if len(rows)!=3:
        raise ValueError("incomplete replay")


if __name__=="__main__":
    main()
