"""Archive the accepted 67-cutoff ZIP after checking its bytes, kernel records and source tree."""
from hashlib import sha1, sha256
from io import BytesIO
import base64
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile

REPO="tharunekam/math-work"
BRANCH="research/math-fleet/w843"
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
    blob=gh("git/blobs",{"content":base64.b64encode(packet).decode(),"encoding":"base64"})["sha"]
    if blob!=sha1(b"blob "+str(len(packet)).encode()+b"\0"+packet).hexdigest():raise ValueError("wrong archived blob")
    path=BASE+"canonical-67-original.zip"
    for _ in range(4):
        head=gh("git/ref/heads/"+BRANCH)["object"]["sha"]
        found=subprocess.run(["gh","api",f"repos/{REPO}/contents/{path}?ref={head}"],capture_output=True)
        if found.returncode==0:
            if json.loads(found.stdout)["sha"]!=blob:raise ValueError("existing receipt differs")
            print(json.dumps({"original":ARTIFACT,"git_blob":blob,"head":head,"status":"already archived"}))
            return
        if "404" not in found.stderr.decode():raise RuntimeError("cannot establish that the path is unused")
        tree=gh("git/commits/"+head)["tree"]["sha"]
        tree=gh("git/trees",{"base_tree":tree,"tree":[{"path":path,"type":"blob","mode":"100644","sha":blob}]})["sha"]
        new=gh("git/commits",{"parents":[head],"tree":tree,"message":"Archive the byte-exact 43-module cutoff-67 kernel receipt; 0 sorry"})["sha"]
        payload=json.dumps({"sha":new,"force":False}).encode()
        changed=subprocess.run(["gh","api","--method","PATCH",f"repos/{REPO}/git/refs/heads/{BRANCH}","--input","-"],input=payload,capture_output=True)
        if changed.returncode:
            if gh("git/ref/heads/"+BRANCH)["object"]["sha"]!=head:continue
            raise RuntimeError("guarded non-force update failed")
        actual=gh("git/ref/heads/"+BRANCH)["object"]["sha"]
        if gh("contents/"+path+"?ref="+actual)["sha"]!=blob:raise ValueError("archive readback differs")
        print(json.dumps({"original":ARTIFACT,"git_blob":blob,"head":actual,"commit":new,"status":"archived"}))
        return
    raise RuntimeError("concurrent worker updates prevented the exact archive")


if __name__=="__main__":
    main()
