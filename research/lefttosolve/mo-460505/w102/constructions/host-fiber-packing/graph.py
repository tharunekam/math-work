import json,itertools,numpy as np
N=729; V=np.array([[(a//3**i)%3 for i in range(6)] for a in range(N)],dtype=np.int16);P=3**np.arange(6,dtype=np.int16)
add=((V[:,None,:]+V[None,:,:])%3)@P;neg=(-V%3)@P
pr=np.minimum(np.arange(N),neg);A=[1,3,9,27]
ends=lambda a,b:{int(pr[add[a,b]]),int(pr[add[a,neg[b]]])}

def setup(row):
 S=row['points']+row['extra']; SS=set(S); y=S[4];T=S[14:];assert len(T)==5
 used=set();owned=set();cross=[]
 for i,j,b,c in row['pair_hosts']:
  sh={A[i],A[j],b,c}; vec={int(add[add[x,y0],z]) for x,y0,z in itertools.product((0,A[i],neg[A[i]]),(0,A[j],neg[A[j]]),(0,b,neg[b]))}; ns=set(map(int,pr[list(vec)]))-{0}-sh
  assert len(ns)==9 and not ns&owned
  owned|=ns;used|={tuple(sorted(t)) for t in itertools.combinations(sh,2)}
 for i,a in enumerate(A):
  for b in S[4:]:
   if tuple(sorted((a,b))) not in used:cross.append(tuple(sorted((a,b))))
 for a,b in itertools.combinations(T,2):cross.append(tuple(sorted((a,b))))
 for b in row['extra']:cross.append(tuple(sorted((y,b))))
 for a,b in cross:
  ns=ends(a,b);assert len(ns)==2 and not ns&(owned|SS);owned|=ns
 assert len(cross)==48 and len(owned)==150
 D=A+T; F={0}|SS|{int(neg[s]) for s in S}; E={r for r in range(1,N) if pr[r] not in owned|SS}
 lines={r:{int(add[r,s0]):s for s in D for s0 in (s,neg[s])} for r in E}
 E=sorted(r for r in E if not (set(lines[r])&F))
 # crossing labels with two universal inside neighbours
 C=set(cross); spans={ab:{int(add[x,y0]) for x,y0 in itertools.product((0,ab[0],neg[ab[0]]),(0,ab[1],neg[ab[1]]))} for ab in C}
 edges=[]; forced=[]; witnesses={}
 for r,t in itertools.combinations(E,2):
  if t==neg[r] or {t,int(neg[t])}&lines[r].keys() or {r,int(neg[r])}&lines[t].keys():continue
  # For all 19 inside positives, cap forbids r-t projecting to one of them, not just universal ones.
  if pr[add[r,neg[t]]] in SS:continue
  L={(tuple(sorted((lines[r][z],lines[t][z])))) for z in lines[r].keys()&lines[t].keys()}
  if L:
   if len(L)!=1:continue
   ab=next(iter(L))
   if ab not in C:continue
   cell={int(add[r,h]) for h in spans[ab]};assert t in cell
   if cell& (F|{int(neg[r]),int(neg[t])}):continue
   forced.append((r,t,ab[0],ab[1]));witnesses[(r,t)]=sorted(cell-{r,t})
  edges.append((r,t))
 return dict(E=E,edges=edges,forced=forced,witnesses=[[r,t,w] for (r,t),w in witnesses.items()],S=S,D=D,cross=cross,owned=sorted(owned))
if __name__=='__main__':
 rows=json.load(open('extensions3222.json'))['survivors'];out=[]
 for i,row in enumerate(rows):
  d=setup(row);out.append(d);print(i,len(d['E']),len(d['edges']),len(d['forced']),flush=True)
 json.dump(out,open('graphs.json','w'))
