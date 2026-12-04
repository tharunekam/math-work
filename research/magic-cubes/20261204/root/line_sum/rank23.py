"""Exact local joining of a full rank-one axis to the positive rank-eleven sum list."""
from pathlib import Path
from fractions import Fraction as F
from collections import deque
import json,sys,hashlib
import numpy as np
from sympy import primerange
from product import add,neg,exact_at,cube_root,all_points
from verify_cube_witness import verify
here=Path(__file__).resolve().parent
D=13293998056584952174157235
def zp(x,p):
    x=F(x)
    return x.numerator*pow(x.denominator,-1,p)%p if x.denominator%p else None
def pair_mod(P,d,s,p):
    if P is None or P[0]==0:return None
    x,y=P;k=s*pow(6*x,-1,p)%p
    return k*(36*d+y)%p,k*(36*d-y)%p
def qr(P,d,s):
    if P is None or not P[0]:return None
    x,y=P
    return s*(36*d+y)/(6*x),s*(36*d-y)/(6*x)
def main():
    path=Path(sys.argv[1]);cap=int(sys.argv[2]);outpath=Path(sys.argv[3])
    rows=[]
    for l in path.read_text().splitlines():
        a,b,c,e=map(int,l.split());u,v=F(a,b),F(c,e);assert 0<u<v and u**3+v**3==D
        rows.append((u,v))
    primes=[int(n) for n in primerange(13,600) if n%3==1 and D%int(n)]
    basis=[tuple(map(F,l.split())) for l in (here.parents[1]/'w14_constructive/rank11/fermat_basis.tsv').read_text().splitlines()]
    assert len(basis)==11
    small=next(r for r in json.loads((here/'rank22_third.json').read_text()) if r['selmer']['upper']==1)
    h=int(small['d']);P=tuple(map(F,small['visible']));U,V=map(int,small['primitive_pair'])
    allruns=json.loads((here/'rank22_4.json').read_text())['runs'];ret=[]
    for ik,jk,si,sj in small['row_keys']:
     a=next(r for r in allruns if r['seed_indices']==[ik,jk] and r['shared_root_choices']==[si,sj])
     top=list(map(F,a['top']));total=F(a['total']);scale=F(a['scale']);midscale=(top[0]+top[2])*int(small['scale'])/(U+V)
     assert midscale**3*h==total-top[1]**3 and set(qr(P,h,midscale))=={top[0],top[2]}
     for first,omit,leftscale,rightscale in [(0,jk,scale,F(1)),(2,ik,F(1),scale)]:
      last=2-first
      ms=np.r_[np.arange(-cap,-1,dtype=np.int32),np.arange(2,cap+1,dtype=np.int32)]
      row_indices=np.asarray([i for i in range(len(rows)) if i!=omit],dtype=np.int32)
      used=[];data=[];local_sizes=[];ctrl=0
      for p in primes:
       vals=[zp(x,p) for x in (total,leftscale,rightscale,midscale,*P,*top)]
       if any(x is None for x in vals) or any(vals[j]==0 for j in (1,2,3)) or h%p==0:continue
       T,ls,rs,ss,X,Y=vals[:6]
       basisp=[]
       for x,y in basis:
        xx=zp(x,p);yy=zp(y,p)
        if xx is None:
         assert yy is None;basisp.append(None)
        else:
         assert yy is not None and (yy*yy-xx**3+432*D*D)%p==0;basisp.append((xx,yy))
       gs=all_points(basisp,p);local_sizes.append(len(gs))
       admit=np.zeros(p,dtype=bool)
       for pt in gs:
        pl=pair_mod(pt,D%p,rs,p)
        if pl is not None:admit[pow(pl[0],3,p)]=True
       for sign in (-1,1):
        v=vals[6+(last+sign)%3];assert admit[pow(v,3,p)];ctrl+=1
       l=np.asarray([p if (v:=zp(rows[vid][0],p)) is None else pow(ls*v%p,3,p) for vid in row_indices],dtype=np.int32)
       pos=[];negative=[];pt=None
       for n in range(1,cap+1):
        pt=add(pt,(X,Y),p)
        if n==1:continue
        yy=pair_mod(pt,h%p,ss,p)
        pos.append(p if yy is None else pow(yy[0],3,p));negative.append(p if yy is None else pow(yy[1],3,p))
       m=np.asarray(negative[::-1]+pos,dtype=np.int32);assert len(m)==len(ms)
       mask=admit[(T-np.arange(p+1,dtype=np.int32)[:,None]-l[None,:])%p]
       mask[p,:]=True;mask[:,l==p]=True
       data.append((m,np.packbits(mask,axis=1,bitorder='little')));used.append(p)
       if len(used)>=38:break
      assert len(used)>=30
      hits=[];full=[]
      for start in range(0,len(ms),144):
       masks=None
       for m,table in data:
        values=table[m[start:start+144]]
        if masks is None:masks=values.copy()
        else:masks&=values
        if not masks.any():break
       at,br=np.nonzero(np.unpackbits(masks,axis=1,count=len(row_indices),bitorder='little'))
       for t,z in zip(at,br):
        n,idx=int(ms[start+int(t)]),int(row_indices[int(z)])
        H=qr(exact_at([P],(n,)),h,midscale);K=tuple(leftscale*v for v in rows[idx])
        info={'multiple':n,'row_index':idx}
        if H is None:info['outcome']='not affine'
        elif min(H)<=0:info['outcome']='signed or zero'
        else:
         gg=tuple(cube_root(total-H[t]**3-K[t]**3) for t in range(2))
         if None in gg:info['outcome']='forced values not both positive cubes'
         else:
          cols={1:H,first:K,last:gg}
          ar=[top]+[[cols[c][t] for c in range(3)] for t in range(2)]
          if len({w for rr in ar for w in rr})<9:info['outcome']='repetition'
          else:
           inp={'kind':'semimagic_roots','roots':[[str(w) for w in rr] for rr in ar]}
           full.append({'input':inp,'exact':verify(inp)});info['outcome']='full'
        hits.append(info)
      ret.append({'row_key':[ik,jk,si,sj],'chosen_rank11_axis':first,'unbounded_rank11_axis':last,'rank_one_cap':cap,'chosen_positive_rows':len(row_indices),'pairs':len(row_indices)*len(ms),'used_primes':used,'local_full_rank11_image_orders':local_sizes,'control_checks':ctrl,'exact_survivors':hits,'full_witnesses':full})
    out={'scope':'Two exact 11,1,11 fixed line rows; one rank-eleven group unbounded at each check','positive_input_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'runs':ret,'sum_tests':sum(x['pairs'] for x in ret),'witnesses':sum(len(x['full_witnesses']) for x in ret)}
    outpath.write_text(json.dumps(out,indent=2)+'\n');print(out['sum_tests'],[len(x['exact_survivors']) for x in ret],out['witnesses'])
if __name__=='__main__':main()
