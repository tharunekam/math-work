"""Mark each 405-edge deletion of the 21357 classified size-484 order-18 systems."""
import argparse,collections,gzip,hashlib,itertools,json,math,time
from pathlib import Path
from canon_validate import label
def load(path,width,expected):
    raw=gzip.decompress(Path(path).read_bytes());assert hashlib.sha256(raw).hexdigest()==expected
    return [int.from_bytes(raw[i:i+width],'little') for i in range(0,len(raw),width)]
old=load('parents17.gz',85,'67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9')
roots={label(17,h.to_bytes(85,'little'))[0]:i for i,h in enumerate(old)}
assert len(roots)==2028
parents=load('size484-from405.roster.gz',102,'7b32490132d05356fe58feba0b3b10ca0baffa34466b122c025b96d955b0c09e')
T=list(itertools.combinations(range(18),3));sub=list(itertools.combinations(range(17),3));pairs=list(itertools.combinations(range(17),2));ix={t:i for i,t in enumerate(sub)};px={p:i for i,p in enumerate(pairs)}
maps={}
for u in range(18):
    positive=[];incident=[]
    for j,t in enumerate(T):
        w=tuple(v-(v>u) for v in t if v!=u)
        if u in t:incident.append((j,w))
        else:positive.append((j,1<<ix[w]))
    maps[u]=(positive,incident)
start=time.monotonic();marked=0;rootset=set();hist=collections.Counter()
with open('known484-on405.jsonl.gz','wb') as f,gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as o:
    for i,H in enumerate(parents):
        available=[(H>>j)&1 for j in range(len(T))]
        d=[sum(available[j] for j,p in maps[u][1]) for u in range(18)]
        vs=[u for u,x in enumerate(d) if x==79];assert len(vs)>=2
        hist[len(vs)]+=1
        for u in vs:
            good,hit=maps[u]
            h=sum(v for j,v in good if available[j]);key,pi=label(17,h.to_bytes(85,'little'))
            assert key in roots
            graph=sum(1<<px[tuple(sorted((pi[x],pi[y])))] for j,(x,y) in hit if available[j])
            assert graph.bit_count()==79
            base=int.from_bytes(key,'little')
            o.write((json.dumps([format(base,'x'),i,u,format(graph,'x'),list(pi)],separators=(',',':'))+'\n').encode())
            marked+=1;rootset.add(base)
        if i%3000==0:print(json.dumps({'through':i,'marks':marked,'cores':len(rootset),'seconds':round(time.monotonic()-start,2)}),flush=True)
print(json.dumps({'parents':len(parents),'marks':marked,'represented_405_roots':len(rootset),'multiplicities':hist,'data_sha256':hashlib.sha256(Path('known484-on405.jsonl.gz').read_bytes()).hexdigest()}),flush=True)
