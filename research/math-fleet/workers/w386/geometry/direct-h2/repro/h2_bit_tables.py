"""Render exact experimental H2 tables and independently decompress their three natural-integer codecs."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
import gzip,json,sys
from h2_yes5 import Q
from render_endpoints import N
from central_search import formula,SPLIT
from render import table
from source_descriptors import encode,decoder,directory
from memo_cut import rice
def build(tag):
 core=json.loads((Q/(tag+'-core.json')).read_text());u,v,base,_=formula(SPLIT,2);ns=len(base);S=sorted(core['input_indices'],key=lambda j:encode(base[j-1][0]));L=core['learned_ids'];n=len(S);rid={s:j for j,s in enumerate(S)};dmap={z:j for j,z in enumerate(L)}
 learned=[];sugg=[];occ=[[] for _ in range(2080)];counts=[0]*5;init=[0]*5
 for j,id in enumerate(S):
  c=base[id-1][1];assert len(set(map(abs,c)))==len(c) and 1<=len(c)<=4;counts[len(c)]+=1;init[len(c)]|=1<<j
  for t in c:occ[2*(abs(t)-1)+int(t>0)].append(j)
 for l in gzip.open(Q/(tag+'-core.lrat.gz'),'rt'):
  a=list(map(int,l.split()));z=a.index(0);c=[2*(abs(t)-1)+int(t>0) for t in a[1:z]];learned.append(c);sugg.append([dmap[x] for x in a[z+1:-1] if x>ns])
 assert len(learned)==len(L);freq=Counter(x for c in learned for x in c);ids=sorted(freq,key=lambda z:(-freq[z],z));rank={v:i for i,v in enumerate(ids)};rw=max(ids).bit_length()
 def var_rice(r):
  options=[(rice(r,k),k) for k in range(14)];a,k=min(options,key=lambda q:q[0].bit_length());return (a<<4)+k
 def read_vr(z):
  k=z%16;x=z>>4;t=0;v=[]
  while x>1:
   q=((x^(x+1)).bit_length()-1);x>>=q+1;t+=q*(1<<k)+(x&((1<<k)-1));x>>=k;v.append(t)
  return v
 lit_rows=[sorted(rank[x] for x in c) for c in learned];lr=[var_rice(r) for r in lit_rows];assert [read_vr(t) for t in lr]==lit_rows
 occ_words=[var_rice(r) for r in occ];assert [read_vr(z) for z in occ_words]==occ
 width=(len(L)-1).bit_length();hints=[]
 for c in sugg:
  word=1
  for x in reversed(c):word=(word<<width)+x
  hints.append(word)
 geom=decoder()+directory([encode(base[j-1][0]) for j in S],16)+'end W386Source\n'
 out=Q/(tag+'-tables');out.mkdir(exist_ok=True)
 for nm,txt in [('Geometry',geom),('Learned',table('ranks',[sum(v<<(rw*i) for i,v in enumerate(ids[j:j+32])) for j in range(0,len(ids),32)])+table('learned',lr)),('Incidence',table('occ',occ_words)),('Prior',table('prior',hints)),('Buckets','\n'.join('def init'+str(i)+' : Nat := '+hex(k) for i,k in enumerate(init)))]: (out/(nm+'.lean.part')).write_text(txt)
 sizes={p.stem:p.stat().st_size for p in out.glob('*.part')};rec={'tag':tag,'source_count':len(S),'learned_count':len(L),'learned_hints':sum(map(len,sugg)),'inputs_by_arity':counts,'literal_rows':sum(len(c) for c in learned),'literal_positions':sum(map(len,occ)),'encoded_table_bytes_without_checker':sizes,'total_bytes_without_checker':sum(sizes.values()),'signed_literal_code':'2*(abs(lit)-1)+int(lit>0)','instance_sha256':core['base_cnf_sha256']};(out/'sizes.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec);return S,L,sugg,occ,learned
if __name__=='__main__':build(sys.argv[1])

