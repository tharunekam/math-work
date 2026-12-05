"""Certify strict feasibility on a frozen W113 original N3 frontier using integer witnesses.

Each positive point meets the original quadratic density as well as all linear
requirements. Strict Farkas alternatives, when present, use only the canonical
strict base rows and strict negative tree guards. A third category records
paths for which neither conclusion has been established.
"""
import argparse
import collections
import hashlib
import json
import lzma
import math
import warnings
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings("ignore", category=OptimizeWarning)
EDGES = ((0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def ints(xs):
    fs=[Fraction(float(x)).limit_denominator(10000000) for x in xs]
    d=math.lcm(*(x.denominator for x in fs))
    v=[int(d*x) for x in fs]; g=math.gcd(*v)
    return [x//g for x in v] if g else v
def q(x): return 2*sum(x[i]*x[j] for i,j in EDGES)
def point_ok(rows, strict, x):
    return (len(x)==13 and min(x)>=0 and sum(x)>0 and
            all(dot(row,x)>0 if st else dot(row,x)>=0 for row,st in zip(rows,strict)) and
            25*q(x)>4*sum(x)**2)
def lp(obj,**kwargs):
    return linprog(obj,method="highs",options={"threads":1,"parallel":False},**kwargs)
def process(packet):
    assert packet["cell"]==0 and packet["node"]==3 and len(packet["base"])==46
    m=packet["nodes"];base=packet["base"]
    forms=[np.array([2*((mask>>i)&1)-1 for i in range(13)]) for mask in range(8192)]
    result={};cache={}
    for path in sorted(packet["pending"]):
        extra=[((1 if side=="1" else -1)*forms[m[path[:i]]["mask"]]).tolist() for i,side in enumerate(path)]
        rows=base+extra
        canonical=[i==4 or 13<=i<34 for i in range(len(base))]+[v=="0" for v in path]
        original=canonical[:]
        for i in range(38,45):original[i]=True
        for key,x in cache.items():
            if point_ok(rows,original,x):
                result[path]=dict(point=x)
                break
        else:
            mat=np.asarray(rows);strict=np.asarray(original,dtype=int)
            bounds=[(0,None)]*14
            opts=dict(A_ub=np.c_[-mat,strict],b_ub=np.zeros(len(rows)),A_eq=[np.r_[np.ones(13),0]],b_eq=[1],bounds=bounds)
            initial=lp([0]*13+[-1],**opts)
            xs=[]
            if initial.success and initial.x[-1]>1e-9:
                xs=[initial.x[:13]]; bound=initial.x[-1]*.25
                for trial in range(6):
                    x=xs[-1];iv=ints(x)
                    if point_ok(rows,original,iv):
                        result[path]=dict(point=iv)
                        if len(cache)<20:cache[path]=iv
                        break
                    grad=np.zeros(13)
                    for i,j in EDGES: grad[i]+=x[j];grad[j]+=x[i]
                    r=lp(-grad,A_ub=-mat,b_ub=-strict*bound,A_eq=[np.ones(13)],b_eq=[1],bounds=[(0,None)]*13)
                    if not r.success:break
                    xs.append((x+r.x)/2)
            if path not in result:
                # A positive coefficient on a canonical strict row makes a formal contradiction.
                st=np.asarray(canonical,dtype=int)
                alt=lp(np.ones(len(rows)),A_eq=np.vstack([mat.T,st]),b_eq=[0]*13+[1],bounds=(0,None))
                if alt.success:
                    y=ints(alt.x)
                    assert min(y)>=0 and dot(y,st)>0 and all(sum(int(v)*int(mat[i,j]) for i,v in enumerate(y))==0 for j in range(13))
                    result[path]=dict(strict_dual=[[i,int(v)] for i,v in enumerate(y) if v])
                else:result[path]=dict(unclassified=True)
    return result
if __name__=="__main__":
    parser=argparse.ArgumentParser();parser.add_argument("input",type=Path);parser.add_argument("output",type=Path);args=parser.parse_args()
    raw=args.input.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="6d89342a15ecf31079f1bddc5b3c8584bcb619775082f546b9cccfd5e9b75dab"
    packet=json.loads(lzma.decompress(raw));out=process(packet)
    counts=dict(collections.Counter(next(iter(v)) for v in out.values()))
    body=dict(snapshot_commit="4310b16085d3bf24f42a7070b99a09ca88f50c7b",git_blob="a776f73dfedae1c7949095853fe53c3b923290ce",source_sha256=hashlib.sha256(raw).hexdigest(),counts=counts,cases=out)
    args.output.write_bytes(lzma.compress(json.dumps(body,separators=(",",":"),sort_keys=True).encode()))
    print(len(out),counts,hashlib.sha256(args.output.read_bytes()).hexdigest(),flush=True)
