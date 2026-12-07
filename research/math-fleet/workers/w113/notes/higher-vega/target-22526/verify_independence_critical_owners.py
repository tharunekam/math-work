import json,itertools
from pathlib import Path
import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import gcd
BASE=Path(__file__).resolve().parent
from verify_full_face_collar import ORIGINAL_SHA,read
import numpy as np

from fractions import Fraction
S=(1,2,3,4,5,6,7,8,9,10,12,14)
G=[]
ind=[]
maximal=[]
def setup(original):
 global G,ind,maximal
 G=read(original,ORIGINAL_SHA)['source_rows']
 ind=[m for m in range(4096) if all(not(G[x]>>y&1)for j,x in enumerate(S)for k,y in enumerate(S[:j])if m>>j&m>>k&1)]
 maximal=[m for m in sorted(ind) if all((m|1<<j)not in ind for j in range(12)if not m>>j&1)]

def vec(m):return np.array([(m>>j)&1 for j in range(12)],int)
def problems(owner):
 I=[j for j in range(12)if owner>>j&1]
 if len(I)!=4:return
 P=[(1<<I[0])|(1<<j) for j in I[1:]]
 prev={};neighbor={k:sum(1<<j for j in I if G[S[k]]>>S[j]&1)for k in range(12)if not owner>>k&1}
 for signs in itertools.product((-1,0,1),repeat=3):
  if not any(v==0 for v in signs):continue
  direction=dict(zip(P,signs));direction.update({owner^p:-s for p,s in zip(P,signs)})
  tag={k:direction.get(m,-1 if m.bit_count()<=1 else 1)for k,m in neighbor.items()}
  if 0 not in tag.values():continue
  low=sum(1<<k for k,sg in tag.items()if sg<0);tie=sum(1<<k for k,sg in tag.items()if sg==0)
  eq=[vec(4095),vec(owner)];er=[10,4];ub=[];ur=[]
  def hard(row,b,strict=False):ub.append([*row,int(strict)]);ur.append(b)
  for j in range(12):
   hard(-vec(1<<j),0,True);hard(vec(1<<j),2,True)
  for m in maximal:hard(vec(m),4)
  for m,sg in zip(P,signs):
   if sg:hard(-sg*vec(m),-sg*2,True)
   else:eq.append(vec(m));er.append(2)
  for k,m in neighbor.items():hard(-vec(m),-1,True)
  for m in ind:
   if m&low and m&(low|tie)==m:
    if not any(m|(1<<j) in ind for j in range(12)if (low|tie)>>j&1 and not m>>j&1):
     hard(vec(m),1,True)
  yield signs,eq,er,ub,ur,tag


def homogeneous(E,er,U,ur):
    rows=[];rhs=[]
    for vec_,b in zip(U,ur):
        rows.append([int(b-10*x)for x in vec_[:12]])
        rhs.append(vec_[-1])
    for vec_,b in zip(E,er):
        r=[int(b-10*x)for x in vec_];rows.extend([r,[-x for x in r]]);rhs.extend([0,0])
    return rows,rhs


def make_certificate(original):
    setup(original)
    from scipy.optimize import linprog
    from math import lcm
    ans={}
    for owner in maximal:
        if owner.bit_count()!=4:continue
        store={}
        for sig,E,er,U,ur,tag in problems(owner):
            rows,rhs=homogeneous(E,er,U,ur)
            mat=np.array([*np.transpose(rows),rhs])
            result=linprog(np.ones(len(rows)),A_eq=mat,b_eq=[0]*12+[1],bounds=(0,None),method='highs')
            assert result.success,(owner,sig)
            weights=[F(float(x)).limit_denominator(1000000)for x in result.x];den=lcm(*(x.denominator for x in weights))
            store[','.join(map(str,sig))]=[[j,int(w*den)]for j,w in enumerate(weights)if w]
        ans[str(owner)]=store
    return ans


def verify(original):
    setup(original)
    raw=(BASE/'critical-price-farkas.json').read_bytes();cert=json.loads(raw);counts={};terms=0;max_coeff=0
    for owner in maximal:
        if owner.bit_count()!=4:continue
        rows_by_key=cert[str(owner)]
        expected=set()
        for sig,E,er,U,ur,tag in problems(owner):
            key=','.join(map(str,sig));expected.add(key);y=rows_by_key[key];rows,rhs=homogeneous(E,er,U,ur)
            assert all(type(j)is int and type(w)is int and 0<=j<len(rows) and w>0 for j,w in y)
            assert len({j for j,w in y})==len(y)
            assert all(sum(w*rows[j][i]for j,w in y)==0 for i in range(12))
            assert sum(w*int(rhs[j])for j,w in y)>0
            terms+=len(y);max_coeff=max(max_coeff,max(w for j,w in y))
        assert set(rows_by_key)==expected
        counts[owner]=len(expected)
    assert len(maximal)==19 and len(counts)==17 and sum(counts.values())==219
    assert [m for m in maximal if m.bit_count()==3]==[1664]
    assert [m for m in maximal if m.bit_count()==5]==[668]
    assert set(cert)==set(map(str,counts))
    centres=json.loads((BASE/'original-inward-owner-centres.json').read_bytes())
    assert len(centres)==len(maximal)
    amin=F(1)
    for record in centres:
        m=record['owner'];D=record['den'];r=record['margin_units'];v=record['centre']
        assert len(v)==12 and sum(v)==D and min(v)>=r>0
        assert [S[j]for j in range(12)if m>>j&1]==record['physical_I']
        price=lambda mask:sum(x for j,x in enumerate(v)if mask>>j&1)
        a=price(m);assert 5*(a+r)<=2*D
        assert all(price(o)+r<=a for o in maximal if o!=m)
        for j,x in enumerate(S):
            if m>>j&1:continue
            p=sum(1<<k for k,z in enumerate(S)if m>>k&1 and G[x]>>z&1)
            if 2<=p.bit_count()<=m.bit_count()-2:assert 5*(price(p)-2*a-r)+3*D>=0
        amin=min(amin,F(r,D))
    return dict(original_sha256=ORIGINAL_SHA,physical_independent_sets=len(ind),maximal_owners=len(maximal),
                ternary_cells_per_four_site_owner=counts,true_farkas_contradictions=sum(counts.values()),
                integer_terms=terms,largest_integer_multiplier=max_coeff,
                positive_inward_centres=len(centres),smallest_inward_slack=str(amin),
                certificate_sha256=sha256(raw).hexdigest(),centre_sha256=sha256((BASE/'original-inward-owner-centres.json').read_bytes()).hexdigest())
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    p.add_argument('--generate',action='store_true')
    args=p.parse_args();print(json.dumps((make_certificate if args.generate else verify)(args.original),indent=None if args.generate else 2))
