"""Verify the 32 disjoint source slices and all printed order-ten constructions."""
import collections,gzip,hashlib,itertools,json,math,sys
from pathlib import Path
root=Path(sys.argv[1]);path=Path(sys.argv[2]);out=Path(sys.argv[3]);out.mkdir(exist_ok=True)
raw=gzip.decompress(path.read_bytes());assert hashlib.sha256(raw).hexdigest()=='4025f5cfab145ca792d35f70c6637daeee65e93916299ff1d63919ace74c502d'
h9=[int.from_bytes(raw[i:i+11],'little') for i in range(0,len(raw),11)]
t9=list(itertools.combinations(range(9),3));p9=list(itertools.combinations(range(9),2));pi={p:i for i,p in enumerate(p9)}
t10=list(itertools.combinations(range(10),3));ti={t:i for i,t in enumerate(t10)}
clauses=[sum(1<<pi[p] for p in itertools.combinations(t,2)) for t in t9]
nodes=labelled=0;found=set();rows_by_shard=[]
for s in range(32):
    d=root/f'shard-{s:02d}';w=d/'witnesses.jsonl.gz';r=json.loads((d/'receipt.json').read_bytes())
    assert r['complete'] and r['parents']==len(range(s,len(h9),32))
    assert hashlib.sha256(w.read_bytes()).hexdigest()==r['output_sha256']
    last=None;seen=set();local=0
    with gzip.open(w,'rt') as f:
        for line in f:
            i,M,hexLink,perm,hexKey=json.loads(line)
            assert 0<=i<95046 and i%32==s and sorted(perm)==list(range(10))
            if last!=i:
                arr=[j for j in range(len(t9)) if h9[i]>>j&1]
                old=[t9[j] for j in arr];tri=[clauses[j] for j in arr];last=i
            link=int(hexLink,16);key=int(hexKey,16)
            assert link<1<<36 and M==len(old)+link.bit_count() and 72<=M<=75
            assert all(link&t!=t for t in tri)
            H=old+[(*p,9) for j,p in enumerate(p9) if link>>j&1]
            actual=sum(1<<ti[tuple(sorted(perm[v] for v in t))] for t in H)
            assert actual==key and key not in seen
            seen.add(key);local+=1
    assert len(seen)==r['classes']
    found.update(seen);nodes+=r['nodes'];labelled+=r['labelled'];rows_by_shard.append(local)
roster=b''.join(x.to_bytes(15,'little') for x in sorted(found))
(out/'n10-72-75.bin.gz').write_bytes(gzip.compress(roster,mtime=0))
summary={'complete':True,'source_rows':95046,'source_shards':32,'nodes':nodes,'labelled_after_profile':labelled,
    'shard_counts':rows_by_shard,'classes':len(found),'histogram':dict(sorted(collections.Counter(x.bit_count() for x in found).items())),
    'uncompressed_roster_sha256':hashlib.sha256(roster).hexdigest(),'bytes_per_mask':15}
(out/'receipt.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
