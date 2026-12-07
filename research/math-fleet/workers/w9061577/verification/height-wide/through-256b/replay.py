from pathlib import Path
import re, json, hashlib
p=Path(__file__).resolve().parent
root=p.parent.parent/'height-shells'
a,b=128000000001,256000000000
rows=[]
for f in root.glob(f'{a}_{b}_*.txt'):
 fields=f.read_text().strip().split()
 assert fields[:2]==['height','8782'] and list(map(int,fields[4:6]))==[a,b],f
 lo,hi=map(int,fields[2:4]);assert f.name==f'{a}_{b}_{lo}_{hi}.txt'
 stats={k:int(v) for k,v in [x.split('=',1) for x in fields[6:]]}
 assert stats['unsignedJ']==hi-lo+1 and stats['witnesses']==0 and len(f.read_text().splitlines())==1,(f,stats)
 rows.append((lo,hi,stats,hashlib.sha256(f.read_bytes()).hexdigest()))
rows.sort();assert len(rows)==1321 and rows[0][0]==1 and rows[-1][1]==2063*b//20000
assert all(x[1]+1==y[0] for x,y in zip(rows,rows[1:]))
tot={k:sum(r[2][k] for r in rows) for k in rows[0][2]};assert tot['unsignedJ']==26406400000
print(json.dumps(dict(height_min=a,height_max=b,first_pair_index=1,last_pair_index=rows[-1][1],contiguous_shards=len(rows),totals=tot,ordered_shard_digest=hashlib.sha256(''.join(r[3] for r in rows).encode()).hexdigest()),indent=2))
