"""Reproduce all fixed-inventory checks for the eleven-anchor 126-square region."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import subprocess


def candidate_masks():
    labels=[k for k in range(3,33) if k not in (25,26)]
    suffix=[0]*(len(labels)+1)
    suffix[-1]=1
    for i in range(len(labels)-1,-1,-1):
        k=labels[i];a=k*(k+1)//2
        suffix[i]=suffix[i+1] | (suffix[i+1]<<a)
    def visit(i,left,mask):
        if left<0 or not (suffix[i]>>left)&1:return
        if not left:yield mask;return
        k=labels[i]
        yield from visit(i+1,left,mask)
        yield from visit(i+1,left-k*(k+1)//2,mask|(1<<(k-1)))
    return list(visit(0,973,0))


def check_square(placements):
    grid=bytearray(126*126)
    labels=set()
    for k,x,y,w,h in placements:
        assert k not in labels and sorted((w,h))==[k,k+1]
        assert 0<=x<=126-w and 0<=y<=126-h
        labels.add(k)
        for j in range(y,y+h):
            for i in range(x,x+w):
                at=i+126*j
                assert grid[at]==0
                grid[at]=1
    assert all(grid)
    return sum(1<<(k-1) for k in labels)


def audit(anchors,solver,budget):
    masks=candidate_masks()
    assert len(set(masks))==len(masks)==5597
    data="".join(f"{m:x}\n" for m in masks)
    command=[str(solver),str(budget)]
    raw=subprocess.check_output(command,text=True,input=data)
    rows=raw.splitlines()
    assert len(rows)==len(masks)
    counts=collections.Counter()
    nodes=0
    witnesses=[]
    partial=[]
    for expected,row in zip(masks,rows):
        hexmask,status,visits,*encoded=row.split()
        assert int(hexmask,16)==expected and status in ("partial","exhausted","witness")
        counts[status]+=1
        nodes+=int(visits)
        if status=="partial":
            partial.append(hexmask)
        if status=="witness":
            marks=[list(map(int,mark.split(","))) for mark in encoded]
            assert sum(1<<(k-1) for k,*_ in marks)==expected
            mask=check_square(anchors+marks)
            witnesses.append(dict(square_mask=hex(mask),region_mask=hexmask,placements=anchors+marks))
    return dict(command=command,budget_per_inventory=budget,counts=counts,nodes=nodes,
                input_sha256=hashlib.sha256(data.encode()).hexdigest(),
                stdout_sha256=hashlib.sha256(raw.encode()).hexdigest(),
                partial=partial,witnesses=witnesses)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("executable",type=Path)
    parser.add_argument("--budget",type=int,default=100000)
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    source=json.loads((here/"square-126-485830303ebfb.json").read_bytes())
    anchors=[row[1:] for row in source["placements"][:11]]
    heights=[0]*126
    for k,x,y,w,h in anchors:
        assert heights[x:x+w]==[y]*w
        heights[x:x+w]=[y+h]*w
    assert heights==[126]*68+[92]*32+[93]*26
    print(json.dumps(audit(anchors,args.executable.resolve(),args.budget),indent=2))
