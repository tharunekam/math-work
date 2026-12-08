"""Compare modular survivors with every exact signed pair proposal on two planted rational targets."""
import argparse,itertools,json,subprocess
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from high_pair_search import possible,stream,wide_rows
from transpose_search import rational_square

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for n in ['maps','binary','out']:ap.add_argument('--'+n,type=Path,required=True)
    ap.add_argument('--points',type=Path,nargs='+',required=True);o=ap.parse_args()
    rows=wide_rows(o.points,o.maps)
    i,gid,(l,r,_,_),pts,s,h=next(row for row in rows if len(row[3])>=8 and rational_square(row[2][0]) and rational_square(row[2][1]))
    pts=pts[:8]
    trials=[(i,j,m,n,k,3) for i,j in itertools.combinations(range(4,8),2) for m in [1,2] for n in [-2,-1,1,2] for k in range(9)]
    trials=[(j,i,m,n,k,v) for i,j,m,n,k,v in trials]
    xcodes=list(possible(pts,trials,l,r));test=(7,5,2,-1,2)
    answers=[]
    for branch in [0,1]:
        X=next(x for x,code in xcodes if code==(*test,branch));a=F(101**2)-X;b=F(257**2)-X
        assert len({0,l,r,a,b})==5
        def keep(x):return all(rational_square(x+v) for v in [0,l,r,a,b])
        expected={code for x,code in xcodes if keep(x)}
        wire=stream([(i,gid,(l,r,a,b),pts,s,h)])
        raw=subprocess.check_output([o.binary.resolve(),'34'],input=wire)
        vals=[tuple(map(int,z.split()[2:])) for z in raw.decode().splitlines() if z.startswith('hit ')]
        got={code for x,code in possible(pts,vals,l,r) if keep(x)}
        assert (*test,branch) in got and got==expected
        answers.append(dict(curve=i,group=gid,branch=branch,pair_and_marked_indices=test,points=8,trials=len(trials),exact_solutions=len(got),native_survivors=len(vals),raw_sha256=sha256(raw).hexdigest()))
    o.out.write_text(json.dumps(answers,indent=2)+'\n');print(answers)
if __name__=='__main__':main()
