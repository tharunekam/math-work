"""Research only. Exact normalized center CRT with independence of outside bits."""
import coupled as c, transport as t
import itertools as it,math,json
from pathlib import Path
b=c.b
def normalized(x,outs):
 R,S=x['R'],x['S'];ps=R+S;d=x['k']//2;Q0=math.prod(ps);A=[];B=[];es=[]
 for g in x['groups']:
  typ=g['type'];q=x['witness'][typ]['q'];w=x['witness'][typ];V=g['V'];xx=[];yy=[]
  for i,p in enumerate(ps):
   r=b.root_small(p)*(-1 if g['h'][i] else 1)
   if q%p==0:
    xx.append((2*d+1)*pow(2,-1,p)%p);yy.append(-pow(2*r,-1,p)%p)
   else:
    z=outs[p];assert z%p not in {d%p,(d+1)%p};xx.append(z);yy.append(0)
  e=(b.crt(xx,ps),b.crt(yy,ps));E=b.mul(V,e);es.append(e)
  A.append([b.add(E,b.mul(V,b.sumz(w['z'][j] for j in I))) for I in w['ix']]);B.append([b.add(E,b.mul(V,b.sumz(w['z'][j] for j in J))) for J in w['iy']])
 return A,B,es
def run(k,options=None):
 b.witness=c.factory(5,'centered',2*k+2);x=b.construct([5],[13],3,k);Q=x['Q'];d=k//2;A0,B0=c.coords(x);base=t.all_palette(A0,B0);assert base[:2]==(x['palette'],x['gcd'])
 opts=options or list(it.product([u for u in range(5) if u not in {d%5,(d+1)%5}],[v for v in range(13) if v not in {d%13,(d+1)%13}]))
 results=[]
 for u,v in opts:
  A,B,e=normalized(x,{5:u,13:v});st=t.all_palette(A,B)
  if st is None:continue
  if st[2]>=Q**4:continue
  assert all(c.valid(x,h,A[h],B[h]) for h in range(len(A)))
  assert math.gcd(st[1],Q)==1
  P=[set(),set()];ps=x['R']+x['S']+[p[0] for p in x['buffer_certificates']];supports={}
  for h,g in it.product(range(len(A)),repeat=2):
   a=x['groups'][h];z=x['groups'][g];D={b.norm(aa)+b.norm(bb)-2*c.dot(aa,bb) for aa in A[h] for bb in B[g]}
   P[int(a['type']!=z['type'])].update(D)
   mask=tuple(i for i,p in enumerate(ps) if x['witness'][z['type']]['q']%p==0 or a['h'][i]==z['h'][i]);supports.setdefault(mask,set()).update(D)
  assert not P[0]&P[1] and sum(map(len,P))==st[0]
  assert all(tuple(i for i,p in enumerate(ps) if lab%p==0)==mask for mask,D in supports.items() for lab in D)
  results.append(dict(u=u,v=v,stats=st,same_type=len(P[0]),cross_type=len(P[1]),normalized_centers=e,support_labels=sum(map(len,supports.values()))))
 print('normalized',x['n'],'valid',len(results),'baseline',base[0],'best',min((r['stats'][0] for r in results),default=None),'min cross',min((r['cross_type'] for r in results),default=None),flush=True)
 return dict(n=x['n'],k=k,Q=Q,baseline=base,attempts=len(opts),results=results)
if __name__=='__main__':
 a=run(3);out=[a];Path(__file__).with_name('normalized-results.json').write_text(json.dumps(out,indent=2)+'\n');out.append(run(5,[(0,0),(1,1),(4,4),(0,4),(1,5)]));Path(__file__).with_name('normalized-results.json').write_text(json.dumps(out,indent=2)+'\n')
