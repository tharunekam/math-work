"""Validate root-to-row and root-to-root embeddings against the immutable original adjacency data."""
import collections, hashlib, inspect, json
from pathlib import Path
import sys
worker=Path(sys.argv[1]).resolve(); sys.path.insert(0,str(worker/'search'))
from check_growth_physical import inputs, add_edge, neighbors_of, replay
from geodesic_surplus import packed_rows
from pack_growth_bank import rows_of_addresses
distance=int(sys.argv[2]); first,second,out=map(Path,sys.argv[3:6]);source,plan=inputs(worker,distance)
row_patterns={}; guards={};entries={}
raw_rows=packed_rows(source)
for i,((order,edges,pivot,_,_),addresses) in enumerate(zip(raw_rows,rows_of_addresses(source,plan),strict=True)):
    rows=neighbors_of(order,edges);row_patterns[i]=rows[:order]
    for j,address in enumerate(addresses):
        if address:
            guards[i,j]=add_edge(rows,pivot,j)[:max(order,j+1)];entries[i,j]=address

def verify(small,large,mapping):
    if not (len(mapping)==len(small) and mapping[:2]==[0,1] and len(set(mapping))==len(mapping) and all(0<=x<len(large) for x in mapping)):raise ValueError('not a marked injection')
    for i,neighbor in enumerate(small):
        for j in range(len(small)):
            if (neighbor >> j)&1 and not ((large[mapping[i]]>>mapping[j])&1):
                raise ValueError('missing image edge')

def decode(path,expected,earlier):
    rows=set(); copies={}; roots=set()
    for line in path.read_text().splitlines():
        tag,*data=line.split();data=list(map(int,data));k=tuple(data[:2])
        if k not in expected or k in rows:raise ValueError('unexpected root')
        rows.add(k)
        if tag=='R':
            roots.add(k);continue
        base=tuple(data[2:4]);mapping=data[4:]
        if earlier:
            if not (tag=='C' and base[1]==-1 and base[0]<k[0]):raise ValueError('forward row dependency')
            small=row_patterns[base[0]]
        else:
            if not (tag=='C' and base in roots):raise ValueError('unchecked growth representative')
            small=guards[base]
        verify(small,guards[k],mapping)
        copies[k]=[base,mapping]
    if rows!=expected:raise ValueError('incomplete domain')
    return copies,roots

previous,remaining=decode(first,set(guards),True)
copy,retained=decode(second,remaining,False)
calls=collections.Counter()
body=inspect.getsource(replay); token='stats["states"] += 1'
assert body.count(token)==1
scope=dict(replay.__globals__,calls=calls)
exec(body.replace(token,token+'; calls[origin] += 1'),scope)
summary=scope['replay'](distance,source,plan,raw_rows)
assert set(calls)==set(guards)
def record(c):return [[*k,*b,f] for k,(b,f) in sorted(c.items())]
receipt={'distance':distance,'source_sha256':hashlib.sha256(source.encode()).hexdigest(),
 'roots':len(guards),'earlier':len(previous),'representative_copy':len(copy),'retained':len(retained),
 'input_visits':summary['states'],'earlier_visits':sum(calls[k] for k in previous),'copied_visits':sum(calls[k] for k in copy),'retained_visits':sum(calls[k] for k in retained),
 'earlier_families':record(previous),'growth_families':record(copy),'retained_roots':[[*k,entries[k],calls[k]] for k in sorted(retained)]}
assert receipt['input_visits']==receipt['earlier_visits']+receipt['copied_visits']+receipt['retained_visits']
out.write_text(json.dumps(receipt,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in receipt.items() if not isinstance(v,list)}),flush=True)
