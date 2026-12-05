"""Pinned Lean checker for the binary coordinate perturbation and its order-21 source."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.request import Request, urlopen
from urllib.error import HTTPError
from urllib.parse import quote

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w101"
SOURCE = "research/math-fleet/workers/w101/packing/prefix-macro"
FILES = ("SquareDissectionWarp", "DuijvestijnWarp")
INITIAL = "c07ef99b3eac5ca1ae491fcdfa10f69c2e27e039"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
UPSTREAM = "2d8740180619b8907f610d79d32d9c1e39ef03b8"
GEOMETRY = "75cf24df61666743f205ac68a1d6e4ad55ec7809"
SURVEY = "research/math-fleet/workers/w101/packing/n51-diagonal/binary-squared-square-families-21-24.json"
NAMES = ("OblongPacking.binary_perturbation_tiles", "OblongPacking.Duijvestijn112.tiles_all_scales")
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
MOD = Path(os.environ["WARP_MODULES"])
RESULTS = ROOT / "results"
TOKEN = os.environ.pop("WARP_RECEIPT_TOKEN")
RUN = os.environ["GITHUB_RUN_ID"]


def api(path, payload=None):
    req = Request("https://api.github.com/repos/" + REPO + "/" + path,
                  headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                           "Content-Type": "application/json"},
                  data=None if payload is None else json.dumps(payload).encode(),
                  method="GET" if payload is None else "PUT")
    with urlopen(req, timeout=45) as r:
        return json.load(r)


def source(sha):
    result = {}
    for module in FILES:
        doc = api(f"contents/{SOURCE}/{module}.lean?ref={sha}")
        data = base64.b64decode(doc["content"])
        gitblob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        assert gitblob == doc["sha"]
        result[module] = (gitblob, data)
    return result


def geometry_ok(rows, source):
    corner = {int(k): (int(x),int(y)) for k,x,y in
              re.findall(r"^  \| (\d+) => \((\d+),(\d+)\)$",source,re.M)}
    assert len(corner) == 21 and corner == {k:(x,y) for k,x,y,*_ in rows}
    for idx,axis in enumerate(("xBit", "yBit")):
        expected = set()
        for k,x,y,bx,by,dx,dy in rows:
            a,offset,delta = ((x,bx,dx),(y,by,dy))[idx]
            for line,value in ((a,offset),(a+k,offset+delta)):
                if value == 1:
                    expected.add(line)
        encoded = re.search(r"def "+axis+r" .*?\{([\d,]+)\}",source)
        assert encoded and {int(a) for a in encoded[1].split(",")} == expected


def write_receipt(round_id, receipt):
    content = (json.dumps(receipt, indent=2) + "\n").encode()
    filename = f"warp-{round_id}-{receipt['source_commit'][:12]}.json"
    (RESULTS / filename).write_bytes(content)
    path = f"research/math-fleet/workers/w101/packing/n51-diagonal-results/{RUN}/{filename}"
    body = {"branch": BRANCH, "message": f"mo-314229.R1.H2: record binary warp kernel round {round_id}, exit {receipt['exit_code']}",
            "content": base64.b64encode(content).decode()}
    for attempt in range(4):
        try:
            return api("contents/"+path,body)
        except HTTPError as exc:
            if exc.code not in (409,422):
                raise
            try:
                old=api("contents/"+path+"?ref="+quote(BRANCH,safe=""))
                if base64.b64decode(old["content"]) == content:
                    return
            except HTTPError as find:
                if find.code != 404:
                    raise
            if attempt == 3:
                raise
            time.sleep(2)


def run():
    rows=json.loads((ROOT/"geometry"/SURVEY).read_text())["families"][0]["deltas"]
    assert subprocess.check_output(["git","-C",str(ROOT/"geometry"),"rev-parse","HEAD"],text=True).strip() == GEOMETRY
    stmt=MOD/"OMAStatements"/"S_mo_314229.lean"
    statement_blob=subprocess.check_output(["git","hash-object",str(stmt)],text=True).strip()
    survey_blob=subprocess.check_output(["git","hash-object",str(ROOT/"geometry"/SURVEY)],text=True).strip()
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    sha=INITIAL
    previous=None
    for round_id in range(1,13):
        if previous is not None:
            seen=sha
            for poll in range(120):
                candidate=api("git/ref/heads/"+BRANCH)["object"]["sha"]
                if candidate!=seen:
                    seen=candidate
                    now=source(candidate)
                    if any(now[n][0]!=previous[n][0] for n in FILES):
                        sha=candidate
                        break
                time.sleep(20)
            else:
                raise SystemExit("No changed proof source after 40 minutes")
        modules=source(sha)
        previous=modules
        geometry_ok(rows,modules["DuijvestijnWarp"][1].decode())
        for name,(_,data) in modules.items():
            (MOD/(name+".lean")).write_bytes(data)
        audit=MOD/"Audit.lean"
        audit.write_text("import DuijvestijnWarp\n"+"".join("#print axioms "+x+"\n" for x in NAMES))
        commands=[["lean","-j1","-o",name+".olean",name+".lean"] for name in FILES]+[["lean","-j1","Audit.lean"]]
        phases=[]
        code=0
        for command in commands:
            check=subprocess.run(command,cwd=MOD,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=420)
            phases.append({"command":command,"exit_code":check.returncode,"stdout":check.stdout})
            print("$ "+" ".join(command),flush=True)
            print(check.stdout,flush=True)
            code=check.returncode
            if code or re.search(r"\b(?:warning|error):|sorryAx",check.stdout):
                code=code or 1
                break
        if not code:
            output=phases[-1]["stdout"]
            for name in NAMES:
                match=re.search(re.escape(name)+r"' depends on axioms: \[([^\]]*)\]", output)
                assert match and set(match[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},output
        receipt={"source_commit":sha,"worker":BRANCH,"geometry_commit":GEOMETRY,"geometry_blob":survey_blob,
                 "upstream_commit":UPSTREAM,"canonical_statement_blob":statement_blob,
                 "formal_conjectures_commit":FORMAL,"mathlib_commit":MATHLIB,"lean":version,
                 "source_blobs":{n:blob for n,(blob,_) in modules.items()},
                 "command_for_prerequisite":["lean","-j1","-o","OMAStatements/S_mo_314229.olean","OMAStatements/S_mo_314229.lean"],
                 "prerequisite_stdout":(RESULTS/"canonical-import.log").read_text(),
                 "run":RUN,"round":round_id,"checks":phases,"exit_code":code}
        write_receipt(round_id,receipt)
        if code==0:
            return
    raise SystemExit("No complete passing revision after twelve corrections")


if __name__ == "__main__":
    run()
