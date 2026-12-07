"""Enumerate all rotated one-axis projections for exact side-198 complements."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

def verify(side, boxes):
    occupied = bytearray(side * side)
    used = set()
    for k, x, y, w, h in boxes:
        if k in used or min(w, h) != k or abs(w-h) != 1 or min(x,y) < 0 or x+w > side or y+h > side:
            raise ValueError("invalid oblong")
        used.add(k)
        for j in range(y, y+h):
            start = side*j + x
            if any(occupied[start:start+w]):
                raise ValueError("overlapping rectangles")
            occupied[start:start+w] = bytes([1]) * w
    if not all(occupied):
        raise ValueError("incomplete frame")
    return used

def one(side, labels, limit, offset):
    command = [str(Path("axis").resolve()), "--compact", "0", "1", str(offset)]
    data = " ".join(map(str, [side,len(labels),limit] + [v for k in labels for v in [k,k+1]])) + "\n"
    run = subprocess.run(command, input=data, capture_output=True, text=True, check=True)
    tokens = run.stdout.split()
    if not tokens or tokens[0] not in {"witness", "partial", "excluded"}:
        raise ValueError(run.stdout + run.stderr)
    match = re.search(r"first_rows (\d+)/(\d+) available (\d+) skipped (\d+)", run.stdout)
    if not match or int(match[4]) != offset:
        raise ValueError("missing frontier")
    row = dict(command=command, stdin=data, exit=run.returncode, stdout=run.stdout, stderr=run.stderr,
               verdict=tokens[0], events=int(tokens[1]), complete_axis=int(tokens[2]), coordinate_nodes=int(tokens[3]),
               offset=offset, completed=int(match[1]), available=int(match[3]))
    if tokens[0] == "witness":
        n=len(labels)
        placements=[[k, int(tokens[4+2*i]), int(tokens[5+2*i]), int(tokens[4+2*n+2*i]), int(tokens[5+2*n+2*i])] for i,k in enumerate(labels)]
        if verify(side,placements) != set(labels):
            raise ValueError("wrong inventory")
        row["placements"]=placements
    return row

def publish(path, obj):
    body=json.dumps(obj, indent=2) + "\n"
    Path("results").mkdir(exist_ok=True)
    (Path("results")/path.name).write_text(body)
    if "GITHUB_RUN_ID" not in os.environ:
        return
    endpoint="repos/tharunekam/math-work/contents/"+path.as_posix()
    payload={"branch":"research/math-fleet/w101","message":f"MO-314229: preserve native exact-axis result for {obj['mask']} across {len(obj['runs'])} frontiers; 0 proof placeholders","content":base64.b64encode(body.encode()).decode()}
    for attempt in range(4):
        response=subprocess.run(["gh","api","--method","PUT",endpoint,"--input","-"],input=json.dumps(payload),text=True,capture_output=True)
        if response.returncode==0:
            return
        check=subprocess.run(["gh","api",endpoint+"?ref=research%2Fmath-fleet%2Fw101"],capture_output=True,text=True)
        if check.returncode==0 and base64.b64decode(json.loads(check.stdout)["content"]).decode()==body:
            return
        time.sleep(attempt+1)
    raise RuntimeError(response.stderr)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path)
    ap.add_argument("lane",type=int)
    options=ap.parse_args()
    if one(16,[2,3,4,5,6,7,9],100000,0)["verdict"]!="witness" or one(6,[2,5],100000,0)["verdict"]!="excluded":
        raise ValueError("native exact-axis controls failed")
    data=json.loads(options.input.read_text())
    for index,board in enumerate(data["boards"]):
        if index%3!=options.lane: continue
        mask=int(board["remaining"],16)
        labels=[k for k in range(1,53) if mask & (1 << (k-1))]
        if verify(102,board["tiles"]) != set(range(1,53))-set(labels):
            raise ValueError("wrong 102-square")
        offset=0
        runs=[]
        limit=12000000
        prior=time.monotonic()
        while True:
            r=one(198,labels,limit,offset)
            runs.append(r)
            print(board["remaining"],r["verdict"],r["events"],r["completed"],flush=True)
            offset+=r["completed"]
            status=r["verdict"]
            if status=="excluded" and offset!=r["available"]:
                raise ValueError("exhaustive status disagrees with frontier")
            if status=="witness" and verify(198,r["placements"])|verify(102,board["tiles"])!=set(range(1,53)):
                raise ValueError("wrong complete prefix")
            if status!="partial" or time.monotonic()-prior>=850:
                dest=options.input.parent/"native-198"/(board["remaining"]+"-"+os.environ.get("GITHUB_RUN_ID","local")+"-"+str(len(runs))+".json")
                publish(dest,dict(source=os.environ.get("GITHUB_SHA"),input_sha256=hashlib.sha256(options.input.read_bytes()).hexdigest(),N=52,side=198,mask=board["remaining"],anchor=board["mask"],status=status,run_id=os.environ.get("GITHUB_RUN_ID"),runs=runs))
                prior=time.monotonic()
            if status!="partial":break
            if r["completed"]==0:limit*=2

if __name__=="__main__":
    main()
