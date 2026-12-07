"""Replay all private-site swaps in Ziller and Morack's published maximal sequences.

Input: arXiv:1611.03310v2 ancillary remainders.txt. Each input row is transformed from
half-interval residues to the actual odd-radius interval 1,...,2*omega+1.
"""
from pathlib import Path
import collections,hashlib,itertools,json,re,sys
f=Path(sys.argv[1]);text=f.read_text();patt=re.compile(r'^n=(\d+), p_n=(\d+), omega\(n\)=(\d+), n_seq=(\d+)$',re.M)
blocks=[]
for m in patt.finditer(text):
 n,last,half,count=map(int,m.groups());lines=text[m.end():].splitlines();ps=(2,)+tuple(map(int,lines[1].split()[1:]));assert len(ps)==n and ps[-1]==last
 stock=[]
 for s in lines[2:2+count]:
  payload=s.split('*')[1].split() if '*' in s else s.split()[2:]
  odd=tuple(map(int,payload));assert len(odd)==n-1,(n,s)
  stock.append((1,)+tuple(2*a%p for a,p in zip(odd,ps[1:])))
 assert len(set(stock))==count
 H=2*half+1;ids={v:i for i,v in enumerate(stock)};edges=set();tsizes=collections.Counter();j1hist=collections.Counter();tightfamilies=0;fullclasses=[]
 for i,v in enumerate(stock):
  hits=[tuple(k for k,(p,a) in enumerate(zip(ps,v)) if z%p==a) for z in range(H+2)]
  assert not hits[0] and not hits[-1] and all(hits[1:-1])
  priv=[[]for _ in ps]
  for z,owners in enumerate(hits):
   if len(owners)==1:priv[owners[0]].append(z)
  assert all(priv)
  ones=[k for k,s in enumerate(priv) if len(s)==1];j1hist[str(len(ones))]+=1
  disallow={frozenset(owners) for owners in hits if len(owners)>1 and all(k in ones for k in owners)}
  tight=[]
  for amount in range(len(ones)+1):
   for subset in itertools.combinations(ones,amount):
    if any(a.issubset(subset) for a in disallow):continue
    tight.append(subset)
    for q in subset:
     im=[priv[k][0]%ps[q] for k in subset]
     assert len(set(im))==len(im) and not set(im)&{0,(H+1)%ps[q]}
    if amount==2:
     a,b=subset;new=list(v);new[a]=priv[b][0]%ps[a];new[b]=priv[a][0]%ps[b];j=ids[tuple(new)]
     assert j!=i;edges.add(tuple(sorted((i,j))))
  k=max(map(len,tight));tsizes[str(k)]+=1;tightfamilies+=len(tight)
 adj=[set() for _ in stock]
 for i,j in edges:adj[i].add(j);adj[j].add(i)
 components=[];seen=set()
 for i in range(count):
  if i in seen:continue
  todo=[i];seen.add(i);vv=[]
  while todo:
   j=todo.pop();vv.append(j)
   for z in adj[j]-seen:seen.add(z);todo.append(z)
  components.append(len(vv))
 block=dict(n=n,prime=last,length=H,labelled_maximizers=count,distinct_tight_transposition_edges=len(edges),component_sizes=dict(sorted(collections.Counter(components).items())),max_tight_subfamily_size_distribution=tsizes,one_private_row_count_distribution=j1hist,tight_subsets_over_all_maxima=tightfamilies)
 blocks.append(block)
print(json.dumps({'table_source':'https://arxiv.org/src/1611.03310v2/anc/remainders.txt','table_sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'blocks':blocks,'totals':{'cutoffs':len(blocks),'phases':sum(b['labelled_maximizers']for b in blocks),'edges':sum(b['distinct_tight_transposition_edges']for b in blocks),'components':sum(sum(b['component_sizes'].values())for b in blocks)}},indent=2))
