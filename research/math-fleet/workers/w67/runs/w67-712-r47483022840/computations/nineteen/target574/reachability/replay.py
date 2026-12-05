"""Map every maximum 405-edge deletion of a size-485 parent to its public row."""
import gzip,hashlib,itertools,json,time,collections
from pathlib import Path
from marked19 import relabel,tuples
def load(file,width,sha):
 r=gzip.decompress(Path(file).read_bytes());assert hashlib.sha256(r).hexdigest()==sha
 return [int.from_bytes(r[j:j+width],'little') for j in range(0,len(r),width)]
parents=load('pilotoriginal.gz',85,'67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9')
large=load('roster823.gz',102,'c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257')
A=tuples(17,3);B=tuples(18,3);index={}
for i,h in enumerate(parents):
 k,pi=relabel(17,[a for j,a in enumerate(A) if h>>j&1]);assert k not in index
 # Canonical vertex index -> publicly labelled vertex
 inv=[0]*17
 for v,z in enumerate(pi): inv[z]=v
 index[k]=(i,inv)
out=[[] for _ in parents];visits=0
for j,h in enumerate(large):
 e=[a for z,a in enumerate(B) if h>>z&1]
 for v in range(18):
  if sum(v in t for t in e)!=80:continue
  core=[tuple(i-(i>v) for i in t) for t in e if v not in t];k,lab=relabel(17,core);i,inv=index[k]
  pi=[inv[p] for p in lab]
  assert {tuple(sorted(pi[x] for x in t)) for t in core}=={a for l,a in enumerate(A) if parents[i]>>l&1}
  out[i].append([j,v,pi]);visits+=1
data=json.dumps(out,separators=(',',':')).encode();Path('reach-2028.gz').write_bytes(gzip.compress(data,mtime=0))
cs=collections.Counter(len({x[0] for x in marks}) for marks in out)
rec={'sources':len(out),'parents_size_485':len(large),'exact_405_deletions':visits,'unreachable_sources':cs[0],'reachable_sources':len(out)-cs[0],'number_of_distinct_485_parents_histogram':dict(sorted(cs.items())),'row13_485_parents':sorted({x[0] for x in out[13]}),'raw_sha256':hashlib.sha256(data).hexdigest()}
Path('reach-2028.json').write_text(json.dumps(rec,sort_keys=True)+'\n');print(json.dumps(rec),flush=True)
