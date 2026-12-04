"""Sieve degree-two branch divisors by both signs of elliptic Frobenius.

Run from any directory. Results include both good-rank witnesses and explicit
bad-reduction markers. Each projective residue orbit uses only symmetries of f.
"""
import argparse
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import os
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
RUNTIME = RESEARCH / "elliptic/runtime"
BASE = (HERE / "quadratic_cartier.gp").read_text().split("natural=")[0]
COMPUTE = """
{
  my(f=Mod(1,p)*F);
  if(poldegree(f)!=1350||poldegree(gcd(f,deriv(f))),error("bad original model"));
  if(subst(f,t,1/t)*t^1350!=f && subst(f,t,1/t)*t^1350!=-f,error("reciprocity failed"));
  my(ap=ellap(ellinit([0,0,0,0,16]),p),fk=vector(2,k,f^(k*((p-1)/3))));
  for(l=1,#models,
    my(v=models[l],h=Mod(1,p)*(v[1]*t^2+v[2]*t+v[3]),res=matrix(2,2));
    if(poldegree(h)<1||(v[2]^2-4*v[1]*v[3])%p==0||poldegree(gcd(h,f)),print("DATA ",v," -1 -1 -1 -1");next);
    my(he=h^((p-1)/2));
    for(k=1,2,
      my(n=450*k,prod=he*fk[k],m=matrix(n,n,i,j,polcoef(prod,p*i-j)));
      for(e=1,2,res[k,e]=n-matrank(m-if(e==1,ap,-ap)*matid(n)));
    );
    print("DATA ",v," ",res[1,1]," ",res[1,2]," ",res[2,1]," ",res[2,2]);
  );
}
quit;
"""


def orbit(row,p):
    w=next(i for i in range(2,p) if pow(i,3,p)==1)
    x,y,z=row
    def normalized(v):
        scale=pow(next(n for n in v if n%p),-1,p)
        return tuple(n*scale%p for n in v)
    possibilities=set()
    for a,b,c in ((x,y,z),(z,y,x)):
        for r in [1,w,w*w%p]:
            possibilities.add(normalized((a*r*r,b*r,c)))
    return min(possibilities)


def branch_forms(height):
    for a,b,c in product(range(height+1),range(-height,height+1),range(-height,height+1)):
        if a==0 and b<=0:continue
        if b*b==4*a*c or gcd(gcd(a,b),c)!=1:continue
        yield a,b,c


def read_data(path):
    result={}
    if path.exists():
        for row in path.read_text().splitlines():
            n=[int(x) for x in row.split()]
            assert len(n)==7
            result[tuple(n[:3])]=tuple(n[3:])
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("height",type=int)
    parser.add_argument("primes",type=int,nargs="+")
    args=parser.parse_args()
    candidates=list(branch_forms(args.height))
    out=HERE / "branch_residues"
    out.mkdir(exist_ok=True)
    print("branch height",args.height,"initial projective models",len(candidates),flush=True)
    for p in args.primes:
        groups={}
        for q in candidates:
            reduced=orbit(q,p)
            groups.setdefault(reduced,[]).append(q)
        tab=out/f"p{p}.tsv"
        known=read_data(tab)
        todo=sorted(set(groups)-set(known))
        if todo:
            gp=RUNTIME/"usr/bin/gp"
            env=os.environ.copy()
            env["LD_LIBRARY_PATH"]=str(RUNTIME/"usr/lib/x86_64-linux-gnu")
            code=BASE+f"p={p};models={list(map(list,todo))};\n"+COMPUTE
            with tempfile.NamedTemporaryFile("w",suffix=".gp") as f,tab.open("a",buffering=1) as output:
                f.write(code);f.flush()
                result=subprocess.Popen([gp,"-fq",f.name],env=env,stdout=subprocess.PIPE,text=True)
                for line in result.stdout:
                    if not line.startswith("DATA "):continue
                    vec,vals=line[5:].split("]")
                    row=tuple(int(x) for x in vec.strip(" [").split(","))
                    ns=tuple(map(int,vals.split()))
                    known[row]=ns
                    print(*row,*ns,file=output)
                assert result.wait()==0
        assert all(q in known for q in groups)
        conclusion=Counter()
        candidates=[]
        for q,items in groups.items():
            v=known[q]
            cls="collision" if v[0]<0 else ("excluded" if sum(v)==0 else "Frobenius")
            conclusion[cls]+=len(items)
            if cls!="excluded":candidates.extend(items)
        print("p",p,"residue orbits",len(groups),"new",len(todo),"counts",dict(conclusion),"remaining",len(candidates),flush=True)
        if not candidates:break
    path=HERE/f"branch_unresolved_H{args.height}.tsv"
    path.write_text("".join(" ".join(map(str,row))+"\n" for row in sorted(candidates)))
    print("unresolved",len(candidates),flush=True)


if __name__=="__main__":main()
