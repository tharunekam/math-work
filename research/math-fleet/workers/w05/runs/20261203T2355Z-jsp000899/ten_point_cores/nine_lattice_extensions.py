"""Exactly extend the 490 supplied nine-site Eisenstein-lattice representatives."""
import json,sys
from itertools import product,combinations
from collections import Counter
from math import gcd
from pathlib import Path
from refine_patterns import refinement,matrix
D=Path(__file__).parent
def norm(x,y):return x*x+x*y+y*y
def run():
    catalog=json.loads((D/'reconstructed.json').read_text());known={refinement(matrix(v)) for v in catalog}
    stats=Counter();news=[]
    for ix,row in enumerate(map(json.loads,(D/'nine_lattice25.jsonl').open())):
        P=row['points'];colors=row['palette'];seen=set();hits=0
        lmax=max(sum((b[0]-a[0])*(h[1]-a[1])==(b[1]-a[1])*(h[0]-a[0]) for h in P) for a,b in combinations(P,2))
        # Without any 3 targets at the same fresh length, at most two targets per fresh label remain.
        assert len(P)-2*(6-len(colors))>lmax
        for a,b,c in combinations(P,3):
            def line(b):
                x,y=b[0]-a[0],b[1]-a[1]
                return 2*x+y,x+2*y,norm(*b)-norm(*a)
            L,M,N=line(b);J,K,H=line(c);det=L*K-M*J
            if det==0:continue
            for d,e,f in product(colors,repeat=3):
                x=(d-e+N)*K-M*(d-f+H);y=L*(d-f+H)-J*(d-e+N);q=det
                if q<0:x,y,q=-x,-y,-q
                h=gcd(gcd(x,y),q);x,y,q=x//h,y//h,q//h
                if (x,y,q) in seen:continue
                seen.add((x,y,q));Q=q*q;fresh=[norm(x-i*q,y-j*q) for i,j in P]
                if 0 in fresh:continue
                pal=sorted(set(fresh)|{v*Q for v in colors})
                if len(pal)>6:continue
                mat=[[0]*10 for _ in range(10)]
                for j in range(10):
                    for i in range(j):
                        v=fresh[i] if j==9 else Q*norm(P[i][0]-P[j][0],P[i][1]-P[j][1])
                        mat[i][j]=mat[j][i]=1+pal.index(v)
                key=refinement(mat);hits+=1
                if key not in known:
                    news.append({'seed_index':ix,'seed':P,'extra_eisenstein_numerator_denominator':[x,y,q],'squared_values_times_denominator_squared':pal,'matrix':mat,'refinement_hash':key});known.add(key)
            if len(colors)==6:break
        stats[str(len(colors))+'_seeds']+=1;stats[str(len(colors))+'_completions']+=hits
    return {'known_initial':len(catalog),'counts':dict(stats),'new':news}
if __name__=='__main__':print(json.dumps(run(),indent=2))
