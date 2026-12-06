"""Construct witness paths for every actual forbidden edge in the frozen distance-six trace."""
import hashlib,json,sys,time,zlib
from collections import Counter,defaultdict
from pathlib import Path
worker=Path(sys.argv[1]).resolve();sys.path.insert(0,str(worker/'search'))
from check_growth_physical import inputs,members,replay
from geodesic_surplus import packed_rows
dist=6
bank=[];byPair=defaultdict(list);proofs=[];seen=0;checks=0;attempts=0
def edge(u,v):
    return 1<<(22*min(u,v)+max(u,v))
def path_mask(xs):
    result=0
    for u,v in zip(xs,xs[1:]):result |= edge(u,v)
    return result
def inspect(rows,n,pivot,candidates,blocked):
    global seen,checks,attempts
    seen+=1;bits=0
    for i in range(n):
        for j in members(rows[i]):
            if i<j:bits |= edge(i,j)
    wanted=candidates & blocked
    pending=wanted;ids={}
    for y in members(wanted):
        key=tuple(sorted((pivot,y)))
        for index in byPair[key]:
            attempts+=1
            if bank[index][1] & bits == bank[index][1]:
                ids[y]=index;pending ^= 1<<y;break
    def search(path,used,left):
        nonlocal pending
        if not pending:return
        x=path[-1]
        if not left:
            if not pending & (1<<x):return
            pair=tuple(sorted((pivot,x)))
            xs=tuple(path if pivot<x else reversed(path))
            if len(set(xs))!=len(xs) or len(xs) not in (4,8,16):raise ValueError('invalid simple route')
            mask=path_mask(xs)
            if mask & bits != mask:raise ValueError('missing path edge')
            idx=len(bank);bank.append((xs,mask));byPair[pair].append(idx)
            ids[x]=idx;pending ^= 1<<x;return
        for y in members(rows[x] & ~used):
            if not pending:break
            path.append(y);search(path,used | (1<<y),left-1);path.pop()
    for length in (3,7,15):
        if length < n and pending:search([pivot],1<<pivot,length)
    if pending:raise ValueError('original supposedly forbidden endpoint has no simple path')
    record=[]
    for y in members(wanted):
        idx=ids[y];xs,mask=bank[idx]
        if {xs[0],xs[-1]}!={pivot,y} or not all(rows[u] & (1<<v) for u,v in zip(xs,xs[1:])):raise ValueError('explicit witness does not replay')
        record.append(idx);checks+=1
    proofs.append((n,pivot,candidates,wanted,record))
source,plan=inputs(worker,dist);start=time.monotonic();orig=replay(dist,source,plan,packed_rows(source),inspect)
raw=json.dumps({'witnesses':[xs for xs,m in bank],'states':proofs},separators=(',',':')).encode()
o=Path(__file__).resolve().parent;o.joinpath('witness-six.json.zlib').write_bytes(zlib.compress(raw,9))
out={'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'states':seen,'references':checks,'witnesses':len(bank),'tried_existing':attempts,'lengths':dict(Counter(len(xs)-1 for xs,m in bank)),'plain_bytes':len(raw),'compressed_bytes':len(zlib.compress(raw,9)),'json_sha256':hashlib.sha256(raw).hexdigest(),'compressed_sha256':hashlib.sha256(zlib.compress(raw,9)).hexdigest(),'cases':orig,'seconds':time.monotonic()-start}
o.joinpath('witness-six-census.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
