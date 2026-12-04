"""Count simultaneous good-prime obstructions inside all nine necessary native bad-prime cosets."""
from combine import *
from sympy import Matrix,diag
from itertools import product as cart
src=p.parents[1]/'w14_constructive/triad26';Ts=[];shifts=[];idx=[]
for r in (7,9,10):
 j=json.loads((src/f'local{r}.json').read_text())
 U=Matrix([[int(t) for t in row.split(',')] for row in (src/f'gram{r}.log').read_text().splitlines()[0].strip('[]').split(';')]);assert abs(U.det())==1
 K=Matrix(j['kernel']);T=U*K.T
 assert abs(T.det())==j['order'];idx.append(j['order']);Ts.append(T)
 reps=j['representatives'] if r==7 else [j['coset']]
 shifts.append([U*Matrix(q) for q in reps])
 for i,s in enumerate(shifts[-1]):
  for t in shifts[-1][:i]:assert any(x.q!=1 for x in T.inv()*(s-t))
T=diag(*Ts);grid=json.loads((p/'triad_image.json').read_text());ans=[]
for cidx,z in enumerate(cart(*shifts)):
 a=Matrix.vstack(*z);data={}
 for o in grid['obstructions']:
  rows,bad=constraints(o);m=o['m'];MM=Matrix(rows);A=MM*T;bias=list(MM*a)
  data[o['p'],m]=([[int(x%m) for x in rr] for rr in A.tolist()], [[int((x-y)%m) for x,y in zip(w,bias)] for w in bad])
 def trans(o):return data[o['p'],o['m']]
 out={}
 for m in grid['moduli']:
  A=[o for o in grid['obstructions'] if o['m']==m];s=F(1);detail=[]
  for n in range(1,len(A)+1):
   for S in combinations(A,n):
    k,r,t=comb(S,m,trans);frac=F(k,m**r);s+=(-1)**n*frac
    detail.append([[o['p'] for o in S],k,r,t])
  assert 0<=s<=1;out[m]=dict(density=str(s),subsets=detail)
 ans.append(dict(coset=cidx,shift=[int(x) for x in a],densities=out,conditional_density=str(prod(F(v['density']) for v in out.values()))))
d=sum(F(x['conditional_density']) for x in ans)/prod(idx)
J=dict(native_lattice_indices=idx,nine_cosets=ans,unconditional_exact_density=str(d),relative_to_nine_native_cosets=str(d*F(prod(idx),len(ans))),cosets_surviving=sum(bool(F(v['conditional_density'])) for v in ans))
(p/'conditioned_counts.json').write_text(json.dumps(J,indent=2)+'\n');print('native indices',idx,'surviving cosets',J['cosets_surviving'],'overall',d,'conditional',J['relative_to_nine_native_cosets'])
