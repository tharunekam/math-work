"""Build and independently check physical certificates on intervals of twice the half-width."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

BANK = {4:3, 12:8, 18:11, 24:14}
warnings.filterwarnings("ignore", message="Unrecognized options")

@lru_cache(None)
def windows(half):
    n = 2 * half
    result = []
    for w, cap in BANK.items():
        for d in range(1,(n-1)//(w-1)+1):
            for a in range(n-(w-1)*d):
                bits=sum(1<<(a+j*d) for j in range(w))
                if bits>>half:
                    result.append((bits&((1<<half)-1),bits>>half,(a,d,w,cap)))
    return result

def solve(half, mask):
    best={}
    for left,right,shape in windows(half):
        cap=shape[3]-(mask&left).bit_count()
        if cap<right.bit_count() and (right not in best or cap<best[right][0]):
            best[right]=(cap,shape)
    rows=sorted(best)
    vals=np.array([best[r][0] for r in rows],dtype=np.int64)
    mat=csr_matrix([[(r>>i)&1 for i in range(half)] for r in rows],dtype=np.float64)
    goal=41-mask.bit_count()
    obj=-np.ones(half)
    def step(yes,no):
        for r,cap in zip(rows,vals):
            if (r&yes).bit_count()>cap:
                return ["l",0,[[*best[r][1],1]]]
        bounds=[(1,1) if yes>>i&1 else (0,0) if no>>i&1 else (0,1) for i in range(half)]
        result=linprog(obj,A_ub=mat,b_ub=vals,bounds=bounds,method="highs",options={"threads":1})
        assert result.success
        if -result.fun<goal-1e-7:
            for d in (1,2,3,4,5,6,7,8,9,10,12,15,16,24,30,60,120,1024,1000000):
                w=np.rint(-d*result.ineqlin.marginals).astype(np.int64)
                c=(mat.T@w).astype(np.int64)
                rhs=int(w@vals)+sum(max(0,d-int(c[i])) for i in range(half) if not no>>i&1)
                bonus=sum(max(0,int(c[i])-d) for i in range(half) if yes>>i&1)
                if rhs<goal*d+bonus:
                    return ["l",d,[[*best[rows[j]][1],int(w[j])] for j in np.flatnonzero(w)]]
            raise ArithmeticError("dual reconstruction failed")
        choices=[i for i,x in enumerate(result.x) if 1e-7<x<1-1e-7]
        if not choices:raise ArithmeticError(("integral exception",half,mask,result.x))
        i=min(choices,key=lambda j:abs(result.x[j]-.5))
        return ["s",half+i,step(yes|(1<<i),no),step(yes,no|(1<<i))]
    return step(0,0)

def verify(half,m,tree):
    n=2*half
    def check(t,yes,no):
        if t[0]=="s":
            _,i,on,off=t
            assert half<=i<n and ((yes|no)>>i)&1==0
            return check(on,yes|1<<i,no)+check(off,yes,no|1<<i)
        tag,den,rows=t
        assert tag=="l" and type(den) is int and den>=0
        c=[0]*n;cost=0
        for a,d,w,cap,v in rows:
            assert BANK[w]==cap and v>0 and d>0 and 0<=a and a+(w-1)*d<n
            cost+=v*cap
            for i in range(a,a+d*w,d):c[i]+=v
        assert cost+sum(max(0,den-v) for i,v in enumerate(c) if not no>>i&1)<41*den+sum(max(0,v-den) for i,v in enumerate(c) if yes>>i&1)
        return 1
    return check(tree,m,((1<<half)-1)^m)

def enumerate_all(binary,half):
    masks=[];counts={};records=[]
    for population in range(21,half+1):
        r=subprocess.run([str(binary.resolve()),"--catalogue",str(half),str(population),"/dev/stdout"],capture_output=True,check=True)
        words=[m for (m,) in struct.iter_unpack("<Q",r.stdout)]
        assert words==sorted(set(words)) and all(m.bit_count()==population and m<1<<half for m in words)
        assert all(not(m&m>>d&m>>(2*d)&m>>(3*d)) for m in words for d in range(1,(half-1)//3+1))
        counts[population]=len(words)
        records.append(dict(population=population,stdout_sha256=hashlib.sha256(r.stdout).hexdigest(),diagnostic=r.stderr.decode().strip()))
        masks.extend(words)
        if not words:break
    return sorted(masks),counts,records

def run(half,binary,dest):
    dest.mkdir(parents=True,exist_ok=True)
    words,counts,census=enumerate_all(binary,half)
    print("catalogue",half,counts,flush=True)
    file=dest/f"physical{half}.jsonl.gz"
    progress=Counter()
    with file.open("wb") as raw,gzip.GzipFile(filename="",fileobj=raw,mode="wb",mtime=0) as g:
        for index,m in enumerate(words):
            t=solve(half,m)
            leaves=verify(half,m,t)
            progress["profiles"]+=1
            progress["leaves"]+=leaves
            progress["largest"]=max(progress["largest"],leaves)
            g.write((json.dumps([m,t],separators=(",",":"))+"\n").encode())
            if (index+1)%1000==0:print(index+1,progress,flush=True)
    second=0
    with gzip.open(file,"rt") as f:
        for m,line in zip(words,f,strict=True):
            w,t=json.loads(line);assert m==w
            second+=verify(half,m,t)
    assert second==progress["leaves"]
    report=dict(half=half,width=2*half,upper=40,census=census,counts=counts,verified=progress,
                physical_sha256=hashlib.sha256(file.read_bytes()).hexdigest(),bytes=file.stat().st_size,lean="pending")
    (dest/f"width-{2*half}.json").write_text(json.dumps(report,indent=2)+"\n")
    print(report,flush=True)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("half",type=int);parser.add_argument("enumerator",type=Path);parser.add_argument("output",type=Path)
    args=parser.parse_args()
    run(args.half,args.enumerator,args.output)
