from pathlib import Path
import collections, gzip, hashlib, itertools, json
base=Path(__file__).parent
site_count=13
menu=[list(map(int,row.split())) for row in (base/'menu.txt').read_text().splitlines()]
assert all(sorted(p)==list(range(13)) for p in menu)
counts=collections.Counter(); costs=collections.Counter(); lines_checked=0; pairs=list(itertools.combinations(range(13),2))
with gzip.open(base/'all-colorings.tsv.gz','rt') as f:
 for row in f:
  masks,t,colors=row.split();masks=list(map(int,masks.split(','))); colors=list(map(int,colors.split(',')));perm=menu[int(t)-1]
  assert len(colors)==len(masks) and len(masks)==len(set(masks))
  counts[len(masks)]+=1;cost=0;union=0
  for m in masks:
   assert m<8192 and 3<=m.bit_count()<=5
   union|=m;s=m.bit_count();cost+=s*(s-1)//2-1
  assert union==8191 and cost<=23
  used=[0]*13
  def assign(m,c):
   assert 0<=c<13 and used[c]&m==0
   used[c]|=m
  for m,c in zip(masks,colors):assign(m,c)
  n=len(masks)
  for i,j in pairs:
   edge=(1<<i)|(1<<j)
   hits=sum((edge&m)==edge for m in masks);assert hits<=1
   if hits==0:
    assign(edge,(perm[i]+perm[j])%13);n+=1
  assert n==78-cost and n>=55
  lines_checked+=n;costs[cost]+=1
print(json.dumps(dict(models=dict(counts),lines_checked=lines_checked,costs=dict(costs),archive_sha256=hashlib.sha256((base/'all-colorings.tsv.gz').read_bytes()).hexdigest()),sort_keys=True))
