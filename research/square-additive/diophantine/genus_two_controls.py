"""Compare both multiplicity-aware interpolation searches with unfiltered rational arithmetic."""
import argparse,itertools,json,math,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from genus_two_intersections import multiply,residue

def mult_many(factors):
    f=[F(1)]
    for g in factors:f=multiply(f,g)
    return f

def value(p,x):return sum(c*x**k for k,c in enumerate(p))

def run(binary,m):
    roots=[1,1,2,7,8] if m==3 else [1,1,2,3,7,8]
    g=[F(3),F(2),F(1)] if m==3 else [F(2),F(40),F(1-sum(roots),2),F(1)]
    a=multiply(g,g);b=mult_many([[-F(t),F(1)] for t in roots]);sg=1 if m==3 else -1
    f=[(a[i] if i<len(a) else 0)+sg*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while not f[-1]:f.pop()
    assert len(f)==6 and f[5]==1
    xx=list(map(F,sorted(set(roots))));yy=[abs(value(g,x)) for x in xx];jets=[]
    for x,y in zip(xx,yy):
        h=[y];assert y>0 and value(f,x)==y*y
        for k in range(1,4):
            df=sum(math.comb(i,k)*v*x**(i-k) for i,v in enumerate(f) if i>=k)
            h.append((df-sum(h[i]*h[k-i] for i in range(1,k)))/(2*y))
        jets.append(h)
    data=(' '.join(map(str,[0,len(xx),*f,*[z for p in zip(xx,yy) for z in p]]))+'\n').encode()
    raw=subprocess.check_output([binary.resolve(),'21'],input=data);hits=set()
    for line in raw.decode().splitlines():
        tag,i,*v=line.split()
        if tag=='hit':_,*idx,sgn=map(int,v);hits.add((tuple(idx),sgn))
    total=0;exact={}
    for n in (3,4):
        for idx in itertools.combinations_with_replacement(range(len(xx)),n):
            chosen=sorted(set(idx))[1:]
            for k in range(1<<len(chosen)):
                sign=sum(((k>>j)&1)<<v for j,v in enumerate(chosen));total+=1
                rs=residue(f,xx,jets,idx,sign)
                if rs:exact[idx,sign]=set(rs)
    planted=(0,0,1) if m==3 else (0,0,1,2)
    assert exact[planted,0]=={7,8} and set(exact)<=hits
    return dict(interpolating_degree=m-1,all_interpolants=total,finite_survivors=len(hits),exact_nonempty=len(exact),planted_residual=[7,8],raw_sha256=sha256(raw).hexdigest())

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--binary',type=Path,required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args()
    ds=[run(o.binary,m) for m in (3,4)];o.out.write_text(json.dumps(ds,indent=2)+'\n');print(ds)
if __name__=='__main__':main()
