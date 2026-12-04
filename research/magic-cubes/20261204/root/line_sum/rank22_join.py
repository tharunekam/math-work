"""Two independent copies of one full rank-eleven positive sum chamber."""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from math import gcd
import argparse,hashlib,json,sys
import numpy as np
from sympy import primerange
from sympy.external.gmpy import iroot
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify_cube_witness import verify
D=13293998056584952174157235
def rt(t):
    if t<=0:return None
    a,c=iroot(t.numerator,3);b,d=iroot(t.denominator,3)
    return F(int(a),int(b)) if c and d else None
class Census:
 def __init__(self,path):
    self.rows=[]
    for line in path.read_text().splitlines():
        a,b,c,d=map(int,line.split());u,v=F(a,b),F(c,d)
        assert 0<u<v and u**3+v**3==D
        self.rows.append((u,v))
    self.N=len(self.rows);self.mods=[]
    for pp in primerange(13,1500):
        p=int(pp)
        if p%3!=1 or D%p==0:continue
        def residue(v):return pow(v.numerator*pow(v.denominator,-1,p)%p,3,p) if v.denominator%p else p
        U=np.asarray([[residue(v) for v in lr] for lr in self.rows],dtype=np.int32)
        assert np.all((U[:,0]==p)==(U[:,1]==p))
        good=U[:,0]!=p
        assert np.all((U[good,0]+U[good,1])%p==D%p)
        iscube=np.zeros(p,dtype=bool)
        for z in range(p):iscube[pow(z,3,p)]=True
        self.mods.append((p,U,U.ravel(),iscube))
        if len(self.mods)==46:break
 def run(self,i,j,si,sj):
    N=self.N;X,Y=self.rows[i][1-si],self.rows[i][si]
    Z,W=self.rows[j][sj],self.rows[j][1-sj];k=Y/Z;last=k*W
    total=D+last**3;top=[X,Y,last]
    assert len(set(top))==3 and sum(x**3 for x in top)==total
    reduced=[]
    for p,U,V,cube in self.mods:
        if max(U[i])==p or max(U[j])==p or not U[i,si] or not U[j,sj]:continue
        t=int(U[i,si])*pow(int(U[j,sj]),-1,p)%p
        B=(D+t*int(U[j,1-sj]))%p
        # g=B-A, h=B-((t+1)D-A), A=t*(left lower cube)+(right selected cube)
        n=np.arange(p,dtype=np.int32)
        good=cube[(B-n)%p]&cube[(B-(t+1)*(D%p)+n)%p]
        rctl=1-si if sj==0 else si
        # If the left lower member normalizes to Y, the right is X. Otherwise it is Y.
        assert good[(t*int(U[j,0])+int(U[i,rctl]))%p]
        reduced.append((p,t,U,V,good))
    assert len(reduced)>=16
    masks=None
    for p,t,U,V,good in reduced[:7]:
        table=good[(np.arange(p+1,dtype=np.int32)[:,None]*t+V[None,:])%p]
        table[p,:]=True;table[:,V==p]=True
        this=np.packbits(table,axis=1,bitorder='little')[U[:,0]]
        if masks is None:masks=this
        else:np.bitwise_and(masks,this,out=masks)
    L=[];R=[]
    for block in range(0,N,128):
        a,b=np.nonzero(np.unpackbits(masks[block:block+128],axis=1,count=2*N,bitorder='little'))
        L.append((a+block).astype(np.int32));R.append(b.astype(np.int32))
    l=np.concatenate(L);r=np.concatenate(R)
    valid=(l!=j)&(r//2!=i);l=l[valid];r=r[valid]
    after7=len(l)
    for p,t,U,V,good in reduced[7:]:
        a=U[l,0];b=V[r]
        mask=(a==p)|(b==p)|good[(t*a+b)%p]
        l=l[mask];r=r[mask]
        if not len(l):break
    final=[];full=[]
    for lv,rv in zip(map(int,l),map(int,r)):
        u,v=self.rows[lv];m,n=self.rows[rv//2]
        if rv%2:m,n=n,m
        u*=k;v*=k
        g=rt(total-u**3-m**3);h=rt(total-v**3-n**3)
        item={'left_row':lv,'right_row':rv//2,'right_reverse':rv%2,'second_root':None if g is None else str(g),'third_root':None if h is None else str(h)}
        if g is not None and h is not None:
            ar=[top,[u,g,m],[v,h,n]]
            if len({z for rr in ar for z in rr})==9:
                inp={'kind':'semimagic_roots','roots':[[str(z) for z in rr] for rr in ar]}
                full.append({'input':inp,'result':verify(inp)})
        final.append(item)
    return {'seed_indices':[i,j],'shared_root_choices':[si,sj],'top':[str(z) for z in top],'total':str(total),'scale':str(k),
            'candidate_pairs':2*(N-1)**2,'good_primes':[z[0] for z in reduced],'Latin_controls':len(reduced),'after7':after7,'final_survivors':final,'full_witnesses':full}
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('rows',type=Path);pa.add_argument('count',type=int);pa.add_argument('out',type=Path);args=pa.parse_args()
    census=Census(args.rows);runs=[]
    for i,j in combinations(range(args.count),2):
        for si,sj in product(range(2),repeat=2):
            r=census.run(i,j,si,sj);runs.append(r)
            if r['full_witnesses']:print('FULL EXACT CANDIDATE',r['full_witnesses'],flush=True)
    out={'d':D,'source_sha256':hashlib.sha256(args.rows.read_bytes()).hexdigest(),'unordered_positive_pairs':census.N,'runs':runs,'candidate_pair_comparisons':sum(r['candidate_pairs'] for r in runs),'complete_witness_count':sum(len(r['full_witnesses']) for r in runs)}
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print({'cores':len(runs),'candidates':out['candidate_pair_comparisons'],'residual_after_all_primes':sum(len(r['final_survivors']) for r in runs),'full':out['complete_witness_count']})
