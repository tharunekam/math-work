"""Export the projected constraints by dense Gaussian elimination in the point coordinates."""
import itertools
import json
import sys
from pathlib import Path
import numpy as np
from check_medium_quotients import code,vec,total,bits
from check_five_pencils import ray,pts
ROOT=Path(__file__).resolve().parent
C=json.loads((ROOT/'golay-support.json').read_bytes())['projective_ray_numbers']
def export(boards,stream):
    for idx,s in boards:
        T=pts(s['T']);B=s['medium'];bars=[s['AB_pair'],*s['A_triples'],*s['B_triples'],*s['B_pairs']]
        N=3*len(T)
        def coefficient_rows(center,subset,other=0):
            p=pts(subset);single=len(p)==3
            delta=total(p) if single else tuple((z-y)%3 for z,y in zip(vec(p[1]),vec(p[0])))
            d=code(delta);assert ray(d)==ray(other//27)
            scalar=1 if d==other//27 else -1
            vals=np.zeros((3,N+1),dtype=int)
            for j,c in enumerate(vec(other%27)):
                for i,x in enumerate(p):vals[j,3*T.index(x)+j]=2 if len(p)==2 and i==0 else 1
                vals[j,N]=(scalar*c)%3
            if center==13:return np.asarray([(vals[0]-vals[j])%3 for j in [1,2]])
            if center==B:return vals
            return np.asarray([v for j,v in enumerate(vals) if center!=3**j])
        base=[coefficient_rows(13,s['AB_pair'],B)]
        base+= [coefficient_rows(13,v) for v in s['A_triples']]
        base+= [coefficient_rows(B,v,B) for v in s['B_triples']]
        allopts=[[] for _ in range(3)]
        for m in range(3):
            for j in range(10):
                for group in itertools.combinations(T, 3 if not j else 2):
                    x=bits(group);t=code(total(group)) if not j else code(tuple((v-u)%3 for u,v in zip(vec(group[0]),vec(group[1]))))
                    if ray(t)!=ray((C[j+2] if j else 0)//27) or any((x&a).bit_count()>1 for a in bars):continue
                    allopts[m].append((j,x,coefficient_rows(3**m,x,C[j+2] if j else 0)))
        for oi,ordr in enumerate(itertools.permutations(range(3))):
            P=[s['B_pairs'][j]for j in ordr]
            rows=np.vstack([*base,*[coefficient_rows(3**m,P[m],B) for m in range(3)]])
            i=0;piv=[]
            for j in range(N):
                z=np.flatnonzero(rows[i:,j])
                if not len(z):continue
                t=i+z[0];rows[[i,t]]=rows[[t,i]];rows[i]=rows[i]*rows[i,j]%3
                x=rows[:,j].copy();x[i]=0;rows=(rows-x[:,None]*rows[i])%3;piv.append(j);i+=1
            assert not np.any(rows[i:])
            free=[j for j in range(N+1)if j not in piv];print(idx,oi,len(free)-1,*[s['T']^p for p in P],file=stream)
            for m in range(3):
                for slot,mask,M in allopts[m]:
                    if mask&P[m]:continue
                    residual=((M-M[:,piv]@rows[:i])%3)[:,free]
                    print(m,slot,mask,*[''.join(map(str,r))for r in residual], file=stream)
            print(-1,file=stream)
if __name__=='__main__':
    boards=json.loads((ROOT/'medium-seeds.json').read_bytes())
    args=[int(x) for x in sys.argv[1:]] if len(sys.argv)>1 else list(range(len(boards)))
    export([(i,boards[i]) for i in args],sys.stdout)
