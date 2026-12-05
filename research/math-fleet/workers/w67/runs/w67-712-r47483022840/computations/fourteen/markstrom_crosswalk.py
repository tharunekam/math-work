import hashlib,itertools,json,sys,urllib.request,re
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from html import unescape
from compare_published import inv,iso
base='http://abel.math.umu.se/~klasm/Data/hypergraphs/'
def fetch(url):
 with urllib.request.urlopen(url,timeout=45) as f:
  b=f.read()
 return b,hashlib.sha256(b).hexdigest()
def table():
 b,sha=fetch(base+'coveringdesign.html');s=b.decode('latin1')
 pieces=re.split(r'(?i)N\s*=\s*(\d+)\s*<',s)
 records={}
 for n,part in zip(pieces[1::2],pieces[2::2]):
  n=int(n); k=n-3;t=n-4
  tab=re.search(r'(?is)<table[^>]*>(.*?)</table>',part)
  if tab is None:continue
  grid=[]
  for r in re.findall(r'(?is)<tr[^>]*>(.*?)</tr>',tab.group(1)):
   row=[unescape(re.sub(r'<[^>]*>','',td)).strip() for td in re.findall(r'(?is)<t[dh][^>]*>(.*?)</t[dh]>',r)]
   if row:grid.append(row)
  if not grid or str(t) not in grid[0]:continue
  col=grid[0].index(str(t))
  row=next(r for r in grid[1:] if r[0]==str(k))
  records[n]={'n':n,'k':k,'t':t,'column_index':col,'printed_cell':row[col]}
 return {'url':base+'coveringdesign.html','html_bytes':len(b),'sha256':sha,'extracted_cells':records}
def get(n):
 url=base+f'coveringdesign/covdes-n={n}-k={n-3}-t={n-4}'
 b,sha=fetch(url);U=set(range(n));triples=list(itertools.combinations(range(n),3))
 seen=set();families=[]
 for seg in re.split(rb'(?m)^\s*---\s*$',b):
  if not seg.strip():continue
  blocks=[tuple(map(int,line.split())) for line in seg.splitlines() if line.strip()]
  assert all(len(x)==len(set(x))==n-3 and min(x)>=1 and max(x)<=n for x in blocks)
  missing={tuple(sorted(U-{v-1 for v in x})) for x in blocks}
  assert len(missing)==len(blocks)
  h=frozenset(set(triples)-missing)
  assert all(any(t in missing for t in itertools.combinations(q,3)) for q in itertools.combinations(range(n),4))
  assert h not in seen;seen.add(h);families.append(h)
 return ({'n':n,'source':url,'sha256':sha,'download_bytes':len(b),'designs':len(families),'covering_blocks':len(triples)-len(families[0]),'hyperedges':len(families[0]),'foursets_per_design':len(list(itertools.combinations(range(n),4))),'all_quadruples_hit':True},families)
def main():
 metadata=table()
 with ThreadPoolExecutor(max_workers=4) as ex:cohorts=dict(zip((13,14,15),ex.map(get,(13,14,15))))
 metadata['downloads']=[v[0] for v in cohorts.values()]
 assert [v[0]['designs'] for v in cohorts.values()]==[138,286,8]
 triples=list(itertools.combinations(range(13),3));targets=[]
 for row in Path('canon13/s13e174').read_text().splitlines():
  targets.append(frozenset(t for t,c in zip(triples,row) if c=='1'))
 index={tuple(sorted(inv(h,13)[0])):i for i,h in enumerate(targets)}
 maps=[]
 for k,h in enumerate(cohorts[13][1]):
  i=index[tuple(sorted(inv(h,13)[0]))]; p=iso(h,targets[i],13)
  assert p is not None and {tuple(sorted(p[v] for v in t)) for t in h}==targets[i]
  maps.append({'historical_index':k,'canonical_index':i,'source_to_canonical':p})
 assert len(set(m['canonical_index'] for m in maps))==138
 metadata['explicit_historical_138_transports']=maps
 print(json.dumps(metadata,indent=1))
if __name__=='__main__':main()
