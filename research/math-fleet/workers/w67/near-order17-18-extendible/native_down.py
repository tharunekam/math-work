"""Enumerate all labelled single-edge deletions, grouping isomorphic children.
The independent custom canonicalizer uses invariant color refinement and
exhaustive individualization. Every input edge is processed directly.
"""
import argparse,collections,gzip,hashlib,itertools,json,math,time
from pathlib import Path
from canon_validate import label
p=argparse.ArgumentParser();p.add_argument('--n',type=int,choices=(17,18),required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
N=a.n
cfg={17:('parents17.gz','67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9',405,335,'size404-from335.gz','dd9e76584a2d781804681db5dd9887bf6a7fb23e76d1fc03f1d155ac54fe3ae4'),18:('roster823.gz','c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257',485,405,'size484-from405.roster.gz','7b32490132d05356fe58feba0b3b10ca0baffa34466b122c025b96d955b0c09e')}
source,sha,m,prior,repeated_path,rsha=cfg[N];ts=list(itertools.combinations(range(N),3));w=(len(ts)+7)//8
def rows(path,expected):
 s=gzip.decompress(Path(path).read_bytes());assert hashlib.sha256(s).hexdigest()==expected and len(s)%w==0
 return [s[i:i+w] for i in range(0,len(s),w)]
parents=rows(source,sha);repeated={label(N,x)[0] for x in rows(repeated_path,rsha)}
seen={};hits=collections.Counter();start=time.monotonic();processed=0
for i,parent in enumerate(parents):
 raw=int.from_bytes(parent,'little');indices=[j for j in range(len(ts)) if raw>>j&1]
 assert len(indices)==m
 d=[sum(v in ts[j] for j in indices) for v in range(N)];extremal={v for v,deg in enumerate(d) if deg==m-prior}
 for edge in indices:
    b=(raw^(1<<edge)).to_bytes(w,'little');key,pi=label(N,b);processed+=1
    count=len(extremal.intersection(ts[edge]))
    assert (key in repeated)==(count>=2)
    if key in seen:continue
    seen[key]=(i,edge,pi,count);hits[count]+=1
 if i%100==0:print(json.dumps({'n':N,'through':i,'raw_deletions':processed,'new_classes':len(seen),'seconds':round(time.monotonic()-start,2)}),flush=True)
a.out.mkdir(exist_ok=True)
# Serialize each compact, reconstructible map next to its original-order encoded canonical child.
buf=bytearray();bits=(N-1).bit_length();pw=(N*bits+7)//8
for key,(row,edge,pi,count) in sorted(seen.items(),key=lambda r:int.from_bytes(r[0],'little')):
 perm=sum(x<<(bits*i) for i,x in enumerate(pi))
 buf+=key+row.to_bytes(2,'little')+edge.to_bytes(2,'little')+perm.to_bytes(pw,'little')+bytes([count])
z=gzip.compress(buf,mtime=0);(a.out/'all.bin.gz').write_bytes(z)
summary={'n':N,'target_size':m-1,'complete_for_extendible_systems':True,'input_parents':len(parents),'all_labelled_edge_deletions':processed,
 'classes':len(seen),'with_repeated_optimal_deletions':sum(v for k,v in hits.items() if k>=2),'by_number_of_optimal_deletions':dict(sorted(hits.items())),
 'union_with_repeated_class_census':len(seen|dict.fromkeys(repeated)),'saturated_in_repeated_class_census':len(repeated)-sum(v for k,v in hits.items() if k>=2),
 'witness_record_bytes':w+4+pw+1,'data_sha256':hashlib.sha256(z).hexdigest(),'raw_sha256':hashlib.sha256(buf).hexdigest(),'elapsed_seconds':round(time.monotonic()-start,3)}
(a.out/'receipt.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary),flush=True)
