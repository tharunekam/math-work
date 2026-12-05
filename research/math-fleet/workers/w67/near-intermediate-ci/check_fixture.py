"""Check normalization and offsets on the complete, independently known n7 extremal fixture."""
import gzip,itertools,json,math,struct
from pathlib import Path
p=Path('smoke/combined');rec=json.loads((p/'receipt.json').read_bytes());assert rec['stage']=='7-23' and rec['complete_shards']==2 and rec['nonisomorphic_children']==4 and rec['complete_source_rows']==2
n=7;triples=list(itertools.combinations(range(n),3));higher=list(itertools.combinations(range(n-1),3));pairs=list(itertools.combinations(range(n-1),2))
raw=gzip.decompress((p/'masks.gz').read_bytes());masks=[int.from_bytes(raw[i:i+5],'little') for i in range(0,len(raw),5)]
assert len(masks)==4 and all(z.bit_count()==23 for z in masks)
s=Path('selected.txt').read_text().strip();assert len(s)==20 and s.count('1')==14
base={T for b,T in zip(s,higher) if b=='1'};out=list(gzip.decompress((p/'witness.gz').read_bytes()));w=4+2+4+4
assert len(out)%w==0;by=[set(),set()]
for off in range(0,len(out),w):
 row=bytes(out[off:off+w]);i=struct.unpack_from('<I',row)[0];child=struct.unpack_from('<I',row,6)[0];assert i in (0,1) and child in range(4)
 L=int.from_bytes(row[4:6],'little');z=int.from_bytes(row[10:14],'little');pi=tuple((z>>(4*j))&15 for j in range(7));assert sorted(pi)==list(range(7))
 H=base|{(*T,6) for j,T in enumerate(pairs) if L>>j&1};c=sum(1<<triples.index(tuple(sorted(pi[x] for x in T))) for T in H)
 assert c==masks[child];by[i].add(child)
assert by==[set(range(4)),set(range(4))]
print(json.dumps({'sources_reconstructed':[0,1],'distinct_nonisomorphic_size_23_children':4,'all_postmerge_exact_reconstruction_witnesses':len(out)//w}))
