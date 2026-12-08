"""Isolate the real squared-length solutions before applying the exact seven-pin box theorem."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, isqrt
from pathlib import Path
import hashlib
import json
import re
import subprocess
import time

VARS = ["s1", "s2", "s3", "s4", "inverse"]
UNIT = (0,)*5
ONE = {UNIT: 1}

def var(i):
    return {tuple(int(j == i) for j in range(5)): 1}

def scale(p, c):
    return {a: b*c for a, b in p.items() if b*c}

def add(p, q, sign=1):
    r = dict(p)
    for a,b in q.items():
        r[a] = r.get(a,0) + sign*b
    return {a:b for a,b in r.items() if b}

def mul(p, q):
    r = {}
    for a,b in p.items():
        for c,d in q.items():
            e = tuple(x+y for x,y in zip(a,c))
            r[e] = r.get(e,0) + b*d
    return {a:b for a,b in r.items() if b}

def polynomial(p):
    if not p:
        return ""
    d = 0
    for c in p.values():
        d = gcd(d, c)
    if p[max(p)] < 0:
        d = -d
    monomials = []
    for ex, a in sorted(p.items()):
        c = a // d
        v = "*".join(name if n == 1 else name+"^"+str(n)
                     for name,n in zip(VARS,ex) if n)
        if v:
            monomials.append(("-" if c == -1 else "" if c == 1 else str(c)+"*")+v)
        else:
            monomials.append(str(c))
    return "+".join(monomials).replace("+-","-")

def data_matrix(word):
    A = [[None]*7 for _ in range(7)]
    for c, (i,j) in zip(map(int,word),combinations(range(7),2)):
        A[i][j] = A[j][i] = c
    assert A[0][1] == 0 and set(map(int,word)) == set(range(5))
    return A

def equations(word):
    W = data_matrix(word)
    K = [ONE] + [var(i) for i in range(4)]
    def distance(i,j):
        return {} if i == j else K[W[i][j]]
    G = [[add(add(distance(0,i),distance(0,j)),distance(i,j),-1)
          for j in range(1,7)] for i in range(1,7)]
    indices = list(combinations(range(6),3))
    polynomials = set()
    for ii, row in enumerate(indices):
        for col in indices[ii:]:
            value = {}
            for perm in permutations(range(3)):
                sign = -1 if sum(perm[i]>perm[j] for i,j in combinations(range(3),2))%2 else 1
                term = mul(mul(G[row[0]][col[perm[0]]],G[row[1]][col[perm[1]]]),G[row[2]][col[perm[2]]])
                value = add(value, term, sign)
            if value:
                polynomials.add(polynomial(value))
    saturation = var(4)
    for t in K[1:]:
        saturation = mul(saturation,t)
    for i,j in combinations(range(5),2):
        saturation = mul(saturation,add(K[i],K[j],-1))
    return sorted(polynomials) + [polynomial(add(saturation,ONE,-1))]

def parse_roots(text):
    s = text.replace(" ","").replace("\n","").rstrip(":")
    if s.startswith("[-1"):
        return []
    if s.startswith("[1,"):
        raise ValueError("positive-dimensional ideal")
    tok = re.findall(r"-?\d+/2\^\d+|-?\d+/\d+|-?\d+|[\[\],]",s)
    assert "".join(tok)==s
    def read(j):
        if tok[j]!="[":
            v=tok[j]
            if "^" in v:
                a,n=v.split("/2^")
                return F(int(a),1<<int(n)),j+1
            return F(v),j+1
        out=[];j+=1
        while tok[j]!="]":
            v,j=read(j);out.append(v)
            if tok[j]==",":j+=1
        return out,j+1
    x,j=read(0)
    assert j==len(tok) and x[0]==0
    roots=x[1][1]
    assert all(len(z)==5 and all(len(q)==2 and q[0]<=q[1] for q in z) for z in roots)
    return roots

def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def times(a,b):
    xs = [x*y for x in a for y in b]
    return min(xs),max(xs)
def divp(a,b):
    assert b[0]>0
    return times(a,(1/b[1],1/b[0]))
def sq(a):
    return (0 if a[0]<=0<=a[1] else min(x*x for x in a),max(x*x for x in a))
def sqrtp(a):
    assert a[0]>0
    B=1<<220
    def low(x):
        return isqrt((x.numerator*B*B)//x.denominator)
    return F(low(a[0]),B),F(low(a[1])+1,B)

def project(word, root):
    W=data_matrix(word)
    K=[(F(1),F(1))]+[tuple(x) for x in root[:4]]
    if any(t[1]<=0 for t in K):
        return None
    assert all(t[0]>0 for t in K)
    zero=(F(0),F(0));one=K[0];two=(F(2),F(2))
    def d(i,j):return zero if i==j else K[W[i][j]]
    # Place p0=(0,0), p1=(1,0). Dot differences directly recover x coordinates.
    X=[divp(minus(plus(d(0,i),one),d(1,i)),two) for i in range(7)]
    ys=[minus(d(0,i),sq(X[i])) for i in range(7)]
    if any(t[1]<0 for t in ys):
        return None
    pivot=max(range(7),key=lambda i:ys[i][0])
    if ys[pivot][0]<=0:
        # A distinct collinear seven-point configuration has >=6 distances.
        # Unresolved small intervals must be refined, not silently discarded.
        raise ValueError("no certified positive transverse coordinate")
    y=sqrtp(ys[pivot])
    Y=[divp(minus(divp(minus(plus(d(0,pivot),d(0,i)),d(pivot,i)),two),
                  times(X[i],X[pivot])),y) for i in range(7)]
    coords=[]
    for z in zip(X,Y):
        pair=[]
        for lo,hi in z:
            center=round((lo+hi)*10**10/2)
            assert F(center-3,10**10)<=lo<=hi<=F(center+3,10**10)
            pair.append(str(center))
        coords.append(pair)
    return coords

def run():
    args=ArgumentParser()
    args.add_argument("output",type=Path);args.add_argument("shard",type=int)
    args.add_argument("--shards",type=int,default=8)
    args.add_argument("--only-ids",action="append",type=int,default=[])
    opt=args.parse_args()
    pack=Path(__file__).resolve().parent;opt.output.mkdir(exist_ok=True,parents=True)
    raw=(pack/"seven-five-labelled-patterns.json").read_bytes()
    data=json.loads(raw)
    patterns=[r for r in data["patterns"] if r["externalClass"]=="zerodim"]
    assert len(patterns)==353
    rows=[r for i,r in enumerate(patterns) if i%opt.shards==opt.shard]
    if opt.only_ids:rows=[r for r in patterns if r["idx"] in opt.only_ids]
    summary={"source_head":subprocess.check_output(["git","-C",str(pack),"rev-parse","HEAD"],text=True).strip(),
      "input_sha256":hashlib.sha256(raw).hexdigest(),"tool_package":subprocess.check_output(
      ["dpkg-query","-W","-f=${Package} ${Version}","msolve"],text=True),"shard":opt.shard,"size":len(rows),"results":[]}
    for r in rows:
        t=time.monotonic();idx=r["idx"];word=r["word"];prefix=opt.output/f"word-{idx:04}"
        polys=equations(word)
        inp=prefix.with_suffix(".in");out=prefix.with_suffix(".out")
        inp.write_text(",".join(VARS)+"\n0\n"+",\n".join(polys)+"\n")
        cmd=["msolve","-f",str(inp),"-o",str(out),"-p","200"]
        proc=subprocess.run(cmd,capture_output=True,timeout=1500)
        prefix.with_suffix(".log").write_bytes(proc.stdout+proc.stderr)
        assert proc.returncode==0,(idx,proc.returncode,proc.stdout[-2000:],proc.stderr[-2000:])
        roots=parse_roots(out.read_text());boxes=[]
        for j,root in enumerate(roots):
            xy=project(word,root)
            if xy is not None:boxes.append({"i":j,"pat":idx,"hues":word,"xy":xy})
        bfile=prefix.with_suffix(".json");bfile.write_text(json.dumps(boxes)+"\n")
        script="const g=require(process.argv[1]),s=require(process.argv[2]).map(b=>g(b));if(s.some(x=>x.cappedFormalLeaves!==0))process.exit(2);process.stdout.write(JSON.stringify(s));"
        check=subprocess.run(["node","-e",script,str(pack/"seven-rigid-box-extensions.js"),str(bfile.resolve())],capture_output=True)
        prefix.with_suffix(".stars").write_bytes(check.stdout+check.stderr)
        assert check.returncode==0,(idx,check.returncode,check.stderr[-2000:])
        summary["results"].append({"idx":idx,"input_polynomials":len(polys),"real_roots":len(roots),"squared_length_boxes_checked":len(boxes),
            "rank_or_sign_excluded":len(roots)-len(boxes),"source_command":cmd,"solver_stdout_exit":proc.returncode,"star_solver_exit":check.returncode,
            "elapsed_seconds":round(time.monotonic()-t,3),"root_output_sha256":hashlib.sha256(out.read_bytes()).hexdigest()})
        (opt.output/"receipt.json").write_text(json.dumps(summary,indent=2)+"\n")
        print(idx,len(roots),len(boxes),summary["results"][-1]["elapsed_seconds"],flush=True)
    assert len(summary["results"])==len(rows)
if __name__=="__main__":run()
