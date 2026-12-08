"""Independently enumerate manufactured positive four-generator fibres, including the inner-box boundary."""
from fractions import Fraction as F
from hashlib import sha256
import argparse,json,math,subprocess
from pathlib import Path
from exotic_d1 import root
from exotic_elliptic import plus
from marked_four_lattice import census,datum,good
from pyth_elliptic_box import modpoint,modrat,rational_multiple
from transpose_search import rational_square

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--census-file',type=Path);ap.add_argument('--binary',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args()
    from marked_census import read_census
    grids=read_census(o.census_file)[0] if o.census_file else census([])
    ps=[p for p in range(11,900) if all(p%d for d in range(2,math.isqrt(p)+1))];reports=[]
    for gid,branch,ex,shifted in [(0,0,0,False),(454,1,1,False),(0,0,0,True),(454,1,1,True)]:
        cols,rs,diff,l,r,q,b,base,_=datum(grids[gid],(0,1),ps,1)
        drift=plus(base[0],base[1],q,b) if shifted else None
        v=(-2,1,2,-1) if shifted else (2,-1,1,2)
        def point(v):
            T=None
            for n,P in zip(v,base):T=plus(T,rational_multiple(P,n,q,b),q,b)
            return T
        target=plus(point(v),drift,q,b);assert target and target[0]>0;X=b/target[0] if branch else target[0];u=3*X;w=8*X
        assert rational_square(X) and rational_square(X+l) and rational_square(X+r) and len({F(0),l,r,u,w})==5
        data=[];lines=['0 17']
        for p in ps:
            if any(z.denominator%p==0 for z in (l,r,u,w)):continue
            a,d,aa,bb=[modrat(z,p) for z in (l,r,u,w)]
            if a==d or not a or not d:continue
            pts=[modpoint(P,p) for P in base]
            data.append((p,a,d,aa,bb,pts));pts=pts+[modpoint(drift,p)] if shifted else pts;lines.append(' '.join(map(str,[p,a,d,aa,bb,*[z for pt in pts for z in ((-1,0) if pt is None else pt)]])))
            if len(data)==17:break
        raw=subprocess.check_output([o.binary.resolve(),'2','2',str(ex),*(['--coset'] if shifted else [])],input=('\n'.join(lines)+'\n').encode())
        seen=set()
        for line in raw.decode().splitlines():
            tag,*k=line.split();k=list(map(int,k))
            if tag=='p':seen.add((tuple(k[1:5]),k[5]))
        checked=0;expected=set();positives=set()
        for e in range(-2 if shifted else 0,3):
            for a in range(-2,3):
                for d in range(-2,3):
                    for c in range(-2,3):
                        vv=(a,d,c,e)
                        if not shifted and not e and vv[:3]<=(0,0,0):continue
                        if ex and max(map(abs,vv))<=ex:continue
                        checked+=1;T=plus(point(vv),drift,q,b)
                        for br in range(2):
                            if good(vv,br,data,drift):expected.add((vv,br))
                            if not T or (br and not T[0]):continue
                            xx=b/T[0] if br else T[0]
                            if all(rational_square(xx+k) for k in (0,l,r,u,w)):positives.add((vv,br))
        assert len(data)==17 and seen==expected and positives<=seen and (v,branch) in positives
        reports.append(dict(grid=gid,shifted=shifted,branch=branch,excluded=ex,checked_coefficients=checked,planted_coefficients=v,exact_positives=len(positives),modular_survivors=len(seen),raw_sha256=sha256(raw).hexdigest()))
    o.out.write_text(json.dumps(reports,indent=2)+'\n');print(reports)
if __name__=='__main__':main()
