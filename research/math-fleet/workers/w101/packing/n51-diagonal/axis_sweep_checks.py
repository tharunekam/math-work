"""Compare the event search with an independent geometric skyline on small oblong inventories."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path
import subprocess

def verify(side,labels,xy,wh):
    cells=set()
    for i,k in enumerate(labels):
        x,y=xy[2*i:2*i+2]
        w,h=wh[2*i:2*i+2]
        assert sorted((w,h))==[k,k+1] and 0<=x<=side-w and 0<=y<=side-h
        for col in range(x,x+w):
            for row in range(y,y+h):
                assert (col,row) not in cells
                cells.add((col,row))
    assert len(cells)==side*side

def checks(events,skyline):
    cases=[]
    for mask in range(1,1<<15):
        labels=[k for k in range(1,16) if mask>>(k-1)&1]
        area=sum(k*(k+1) for k in labels)
        side=isqrt(area)
        if side*side==area and side%2==0 and max(labels)<side:
            cases.append((side,labels))
    old=[];new=[]
    for i,(side,labels) in enumerate(cases):
        old.append([i,side,2000000,len(labels),*[v for k in labels for v in (k,k+1,k)]])
        new.append([side,len(labels),2000000,*[v for k in labels for v in (k,k+1)]])
    def run(command,rows):
        inputs="\n".join(" ".join(map(str,r)) for r in rows)
        return subprocess.check_output(command,input=inputs,text=True).splitlines()
    reference=run([skyline],old)
    for mode in ["--memo","--compact"]:
        result=run([events,mode],new)
        assert len(cases)==len(reference)==len(result)
        tally=Counter()
        for (side,labels),baseline,answer in zip(cases,reference,result):
            code=int(baseline.split()[1])
            fields=answer.split()
            assert code>=0 and fields[0]!="partial"
            assert (code==1)==(fields[0]=="witness")
            tally[fields[0]]+=1
            if code:
                n=len(labels)
                verify(side,labels,list(map(int,fields[4:4+2*n])),list(map(int,fields[4+2*n:4+4*n])))
        print(mode,len(cases),dict(tally))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("events",type=Path)
    parser.add_argument("skyline",type=Path)
    args=parser.parse_args()
    checks(str(args.events.resolve()),str(args.skyline.resolve()))
