# Exact independent vector-displacement generator for the two authoritative sections.
# Necessary outside matching/physical-cell support for each surviving inside configuration.
import json,itertools,numpy as np
N=729; V=np.array([[(a//3**i)%3 for i in range(6)] for a in range(N)],dtype=np.int16);P=3**np.arange(6,dtype=np.int16)
add=((V[:,None,:]+V[None,:,:])%3)@P;neg=(-V%3)@P
pr=np.minimum(np.arange(N),neg);A=[1,3,9,27]
ends=lambda a,b:{int(pr[add[a,b]]),int(pr[add[a,neg[b]]])}

import json
rows=[[396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,299], [396,400,254,3,350,377,108,442,451,351,483,321,99,414,368,52,115,462,388]]
# reorder to A,y,L,T; all host labels given by authoritative orientation 111
D=[]
for p in rows:
 D.append(dict(points=p[:4]+[p[13]]+p[4:13]+p[14:17],extra=p[17:],pair_hosts=[[0,1,p[4],p[5]],[2,3,p[6],p[14]],[0,2,p[7],p[8]],[1,3,p[9],p[15]],[0,3,p[10],p[11]],[1,2,p[12],p[16]]]))


for idx,row in enumerate(D):
 if idx not in (0,1): continue
 S=row["points"]+row["extra"]; A=S[:4]; SS=set(S); y=S[4];T=S[14:];assert len(T)==5
 used=set();owned=set();cross=[]
 for i,j,b,c in row['pair_hosts']:
  sh={A[i],A[j],b,c}; vec={int(add[add[x,y0],z]) for x,y0,z in itertools.product((0,A[i],neg[A[i]]),(0,A[j],neg[A[j]]),(0,b,neg[b]))}; ns=set(map(int,pr[list(vec)]))-{0}-sh
  assert len(ns)==9 and not ns&owned
  owned|=ns;used|={tuple(sorted(t)) for t in itertools.combinations(sh,2)}
 for i,a in enumerate(A):
  for b in S[4:]:
   if tuple(sorted((a,b))) not in used:cross.append((i,a,b))
 for a,b in itertools.combinations(T,2):cross.append((4,a,b))
 for b in row['extra']:cross.append((4,y,b))
 for i,a,b in cross:
  ns=ends(a,b);assert len(ns)==2 and not ns&(owned|SS);owned|=ns
 assert len(cross)==48 and len(owned)==150
 F={0}|SS|{int(neg[s]) for s in S}
 K=A+T
 M={r:{int(add[r,s]) for s in K}|{int(add[r,neg[s]]) for s in K} for r in range(1,N) if pr[r] not in owned|SS}
 E={r for r,H in M.items() if not H&F};assert all(len(M[r])==18 for r in E)
 # Pair test: two residual short points cannot be collinear with p or an inside short.
 # If two mandatory secants meet at a nonshort, they have the same host, hence it must have exactly the two indicated inside points and these two outside points.
 # Multiple distinct labels impossible. Contained pair hosts impossible. The entire forced cell must avoid anchor-owned F.
 labels={tuple(sorted((a,b))) for _,a,b in cross}; forced={};edges=set();reasons={}
 for r,t in itertools.combinations(sorted(E),2):
  d=int(add[r,neg[t]]);reason=None
  if pr[d] in SS or t==neg[r] or pr[add[r,t]] in K:reason='cap'
  elif t in M[r] or r in M[t]:reason='endpoint_short'
  else:
   collisions=M[r]&M[t]
   if collisions:
    pairs={tuple(sorted((a,b))) for a,b in itertools.product(K,repeat=2) if a!=b and any(int(add[r,x])==int(add[t,z]) for x,z in itertools.product((a,neg[a]),(b,neg[b])))}
    if len(pairs)!=1 or not pairs<=labels:reason='mandatory_collision'
    else:
     a,b=next(iter(pairs)); cell={int(add[r,add[x,z]]) for x,z in itertools.product((0,a,neg[a]),(0,b,neg[b]))}
     if cell&F:reason='forced_cell_anchor'
     else:forced[r,t]=(a,b)
  if reason:reasons[reason]=reasons.get(reason,0)+1
  else:edges.add((r,t))
 print(idx,'E',len(E),'edges',len(edges),'forced',len(forced),'rejected',reasons,flush=True)
 # Test coverage for each of 48 fixed labels, adding full cap and mandatory nonshort constraints.
 opts=[]
 for k,a,b in cross:
  span={int(add[x,z]) for x,z in itertools.product((0,a,neg[a]),(0,b,neg[b]))}
  ds={int(add[x,z]) for x,z in itertools.product((a,neg[a]),(b,neg[b]))}
  op=set()
  for r in E:
   cell={int(add[r,h]) for h in span}
   if cell&F:continue
   for d in ds:
    t=int(add[r,d]); e=tuple(sorted((r,t)))
    if e not in edges or (e in forced and forced[e]!=tuple(sorted((a,b)))):continue
    # The selected cell contains no nonshort of any other mandatory host through r or t.
    # For s outside the two inside shorts, p+r +/- s or p+t +/- s is on a different host.
    other=set(K)-{a,b}; forbidden={int(add[u,h]) for u in (r,t) for s in other for h in (s,neg[s])}
    if cell&forbidden:continue
    op.add(e)
  opts.append(op)
 def trim(E,opts):
  while True:
   # Each outside point appears on exactly one label through each A and each T.
   covered=[{r for j,(_,a,b) in enumerate(cross) if s in (a,b) for e in opts[j] for r in e} for s in A+T]
   # T on a pair host has 2 additional one-inside hosts, so it need not meet r on a known two-inside host.
   E1=set.intersection(E,*covered[:4],*covered[7:]) # only q,q' mandatory two-inside; K indexes 7,8.
   # All fixed labels must still have nonempty domain.
   new=[{e for e in o if set(e)<=E1} for o in opts]
   print('arc',len(E1),min(map(len,new)),sum(map(len,new)),flush=True)
   if E1==E:return E,opts
   E,opts=E1,new
 E,opts=trim(E,opts)
 json.dump({'row':idx,'candidates':sorted(E),'edges':sorted(e for e in edges if set(e)<=E),'forced':[[*e,*v] for e,v in sorted(forced.items()) if set(e)<=E],'labels':cross,'options':[sorted(o) for o in opts]},open(f'outside-mandatory-{idx}.json','w'),separators=(',',':'))

for idx,row in enumerate(D):
 if idx not in (0,1):continue
 S=row['points']+row['extra'];SS=set(S);K=S[:4]+S[14:];F={0}|SS|{int(neg[s]) for s in S}
 data=json.load(open(f'outside-mandatory-{idx}.json')); E=set(data['candidates']);labels=data['labels'];opts=[{tuple(e) for e in o} for o in data['options']]; edges={tuple(e) for e in data['edges']}; forced={tuple(e[:2]):tuple(e[2:]) for e in data['forced']};label_id={tuple(sorted((a,b))):i for i,(_,a,b) in enumerate(labels)}
 # A forced pair must appear as a legal choice for its forced label.
 reject={e for e,l in forced.items() if e not in opts[label_id[l]]};edges-=reject;forced={e:l for e,l in forced.items() if e in edges};print(idx,'additional forced pair rejects',len(reject))
 assert all(o<=edges for o in opts)
 mandatory={r:{s:{int(add[r,s]),int(add[r,neg[s]])} for s in K} for r in E}
 triples=[]
 for b in S[14:17]:
  out=set()
  for r,t in sorted(edges-forced.keys()):
   for h in (b,neg[b]):
    u=int(add[h,neg[add[r,t]]]);
    if u<=t or u not in E:continue
    if (r,u) not in edges or (t,u) not in edges or (r,u) in forced or (t,u) in forced:continue
    d=int(add[t,neg[r]]);span={int(add[x,z]) for x,z in itertools.product((0,b,neg[b]),(0,d,neg[d]))};cell={int(add[r,x]) for x in span};assert len(cell)==9 and u in cell
    if cell&F:continue
    # all other mandatory secants through r,t,u belong to distinct other residual hosts
    if any(cell&mandatory[v][s] for v in (r,t,u) for s in K if s!=b):continue
    out.add((r,t,u))
  triples.append(out)
  print('one-inside',b,len(out),len({v for t in out for v in t}),flush=True)
 # Fixed-point support: all 9 mandatory K-neighbors have an available group (pair or triple).
 while True:
  covers=[]
  for s in K:
   cover={v for j,(_,a,b) in enumerate(labels) if s in (a,b) for e in opts[j] for v in e}
   if s in S[14:17]: cover|={v for e in triples[S[14:17].index(s)] for v in e}
   covers.append(cover)
  E1=set.intersection(E,*covers)
  opts=[{e for e in o if set(e)<=E1} for o in opts];triples=[{t for t in o if set(t)<=E1} for o in triples]
  print('all K support',len(E1),min(map(len,opts)),sum(map(len,opts)),[len(o) for o in triples],flush=True)
  if E1==E:break
  E=E1
 json.dump({'row':idx,'candidates':sorted(E),'edges':sorted(e for e in edges if set(e)<=E),'forced':[[*e,*v] for e,v in sorted(forced.items()) if set(e)<=E],'labels':labels,'options':[sorted(o) for o in opts],'triple_labels':S[14:17],'triple_options':[sorted(o) for o in triples]},open(f'outside-frontier-{idx}.json','w'),separators=(',',':'))
