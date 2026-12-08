"""Replay both one-coordinate screens on the full fourth shell in increasing offset order."""
from pathlib import Path
from hashlib import sha256
from heapq import heappop,heappush
from itertools import groupby
import json,sys

source,compact,out=map(Path,sys.argv[1:4])
out.mkdir(parents=True,exist_ok=True)
root=next(r for r in json.loads((source/"proth-simultaneous.json").read_bytes()) if r["B"]==128)
m=int(root["m"]);square=m*m;cap=2*m
assert 0<int(root["k"])<2**root["a"] and int(root["k"])%2 and m==int(root["k"])*2**root["a"]+1 and pow(root["w"],(m-1)//2,m)==m-1
fib=[0,1]
while fib[-1]<=square+cap:fib.append(fib[-1]+fib[-2])
screens=json.loads(compact.read_bytes())
def expand(side,power):
    rows=screens[side]["rows"];expected_end=next(i for i in range(2,len(fib)) if fib[i]**power>cap)
    assert [row[0] for row in rows]==list(range(2,expected_end))
    by={};path=out/("B128-"+side+"-axis.txt")
    with path.open("wb") as stream:
        for i,k,tries in rows:
            assert tries>=0
            if k:
                assert k!=i and k>=2 and fib[i]%2==fib[k]%2
                d=fib[k]**power-fib[i]**power;p=square-d;assert d and p>2 and p%2
                by[i]=(k,p)
            else:d=p=0
            stream.write(f"{i} {k} {d} {p} {tries}\n".encode())
    assert sha256(path.read_bytes()).hexdigest()==screens[side]["input_sha256"]
    return by
ordinary=expand("ordinary",1);squared=expand("squared",2)
def ordered():
    heap=[]
    for j in range(2,len(fib)):
        y=fib[j]**2
        if y+1>cap:break
        heappush(heap,(y+1,j,2,y))
    while heap:
        u,j,i,y=heappop(heap)
        nxt=fib[i+1]+y
        if nxt<=cap:heappush(heap,(nxt,j,i+1,y))
        if fib[i]%2 or fib[j]%2:yield u,j,i
counts={};pairs=distinct=covered=0;digest=sha256();missing=[]
for u,rows in groupby(ordered(),lambda r:r[0]):
    distinct+=1;witness=None;first=None
    for _,j,i in rows:
        pairs+=1
        if first is None:first=(i,j)
        if witness is not None:continue
        if j in squared:t,p=squared[j];s=i
        elif i in ordinary:s,p=ordinary[i];t=j
        else:continue
        assert p+fib[s]+fib[t]**2==square+u<(m+1)**2 and (fib[s]%2 or fib[t]%2)
        witness=(i,j,s,t,p)
    if witness is None:
        missing.append(first);continue
    i,j,s,t,p=witness
    digest.update(f"{u},{i},{j},{s},{t},{p}\n".encode())
    counts[p]=counts.get(p,0)+1;covered+=1
assert pairs==902973 and distinct==902023 and covered+len(missing)==distinct and sum(counts.values())==covered
missing_file=out/"remaining-index-pairs.tsv"
missing_file.write_text("".join(f"{i} {j}\n" for i,j in missing))
record={"root":str(m),"ordinary_coordinates":len(screens["ordinary"]["rows"]),"squared_coordinates":len(screens["squared"]["rows"]),"successful_ordinary_coordinates":len(ordinary),"successful_squared_coordinates":len(squared),"original_pairs":pairs,"original_distinct_offsets":distinct,"covered_distinct_offsets":covered,"remaining_distinct_offsets":len(missing),"distinct_screened_candidates":len(counts),"sorted_witness_sha256":digest.hexdigest(),"compact_axes_sha256":sha256(compact.read_bytes()).hexdigest(),"remaining_pair_table_sha256":sha256(missing_file.read_bytes()).hexdigest(),"primality":"probable-prime screening with exact Fibonacci equalities; certificate acceptance is tracked separately","exit":0}
(out/"summary.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
