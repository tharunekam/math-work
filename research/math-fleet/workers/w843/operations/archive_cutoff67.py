"""Archive the accepted 67-cutoff ZIP after checking its bytes, kernel records and source tree."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from runpy import run_path
import subprocess
from zipfile import ZipFile

REPO="tharunekam/math-work"
BASE="research/math-fleet/workers/w843/verification/"
RUN=47556582543
ARTIFACT=15951110015
SOURCE="c63a91f3bbfc9e8e8b37ceeffc23465a78d60457"
DIGEST="ae37fb3f138bd5bfe2a1501e9140d0d1fd0069557788a6015a0a6c6360d53303"


def gh(route, payload=None):
    cmd=["gh","api",f"repos/{REPO}/"+route]
    if payload is None:
        return json.loads(subprocess.check_output(cmd))
    return json.loads(subprocess.check_output([*cmd,"--method","POST","--input","-"],input=json.dumps(payload).encode()))


def main():
    meta=gh("actions/artifacts/"+str(ARTIFACT))
    if meta["digest"]!="sha256:"+DIGEST or meta["workflow_run"]["id"]!=RUN or meta["workflow_run"]["head_sha"]!=SOURCE:
        raise ValueError("incorrect original Actions archive")
    packet=subprocess.check_output(["gh","api",f"repos/{REPO}/actions/artifacts/{ARTIFACT}/zip"])
    if len(packet)!=63510 or sha256(packet).hexdigest()!=DIGEST:
        raise ValueError("incorrect ZIP bytes")
    with ZipFile(BytesIO(packet)) as z:
        if z.testzip() is not None:raise ValueError("damaged ZIP member")
        data=json.loads(z.read("commands.json"))
        summary=json.loads(z.read("success.json"))
        if len(data)!=43 or summary.get("modules")!=43 or summary.get("exit")!=0 or summary.get("theorems")!=sum(len(q["axioms"]) for q in data):
            raise ValueError("unexpected kernel result schema")
        if z.read("evidence-commit.txt").decode().strip()!=SOURCE:raise ValueError("wrong worker")
        for row in data:
            mod=row["module"];body=z.read("sources/"+mod+".lean")
            if row["exit"]!=0 or row["source_sha256"]!=sha256(body).hexdigest():raise ValueError(mod)
            for vals in row["axioms"].values():
                if not set(vals)<={"propext","Classical.choice","Quot.sound"}:raise ValueError(mod)
        if "Fleet687.Exact67.exact_on_interval" not in data[-1]["axioms"]:raise ValueError("wrong conclusion")
    writer = run_path(str(Path(__file__).with_name("archive_worker_receipt.py")))["preserve"]
    print(json.dumps(writer(packet, ARTIFACT, BASE + "canonical-67-original.zip",
                            "Archive the byte-exact 43-module cutoff-67 kernel receipt; 0 sorry")))



if __name__=="__main__":
    main()
