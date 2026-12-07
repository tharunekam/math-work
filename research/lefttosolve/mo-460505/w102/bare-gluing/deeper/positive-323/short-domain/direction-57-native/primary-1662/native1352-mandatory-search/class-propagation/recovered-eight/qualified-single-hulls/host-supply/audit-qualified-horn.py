"""Prove every projected sign by an explicit path or an exhausted original marked carrier set."""
import argparse,base64,collections,hashlib,json,struct,zlib
from pathlib import Path
N=2187
def add(a,b):return sum(((a//q+b//q)%3)*q for q in (1,3,9,27,81,243,729))
def decode(s):return zlib.decompress(base64.b64decode(s))
def sha(d):return hashlib.sha256(d).hexdigest()
def bit(d,i):return (d[i>>3]>>(i%8))&1
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for v in ("geometry","rows","evidence","out"):p.add_argument(v,type=Path)
    a=p.parse_args();hs=a.geometry/"host-supply"
    q=json.loads(a.evidence.read_bytes());old=json.loads((hs/"global-native-final/projected.json").read_bytes())
    inter=json.loads((hs/"global-short/translated-intersections.json").read_bytes())
    cube=bytearray(decode(inter["bitmask_zlib_base64"]));assert sha(cube)==q["previous_signed"]
    native=bytearray(decode(old["native_zlib_base64"]));assert sha(native)==q["previous_native"]
    signed=json.loads((hs/"exact/single-space-implications.json").read_bytes())
    arrows=decode(signed["implication_pairs_LE32_zlib_base64"]);assert sha(arrows)==q["signed_host_horn_sha256"]
    adj=collections.defaultdict(set)
    for u,v in struct.iter_unpack("<II",arrows):adj[u].add(v)
    assert inter["additional_implications_for_unexcluded_shorts"]==q["extra_signed_edges"]
    for u,vs in q["extra_signed_edges"].items():adj[int(u)].update(vs)
    neg=[add(v,v) for v in range(N)];rep=[min(i,neg[i]) for i in range(N)]
    def arms(d,t):return {d,rep[add(d,t)],rep[add(d,neg[t])]}
    def canon(d,t):return N*min(arms(d,t))+t
    axioms={canon(*map(int,l.split())) for l in (a.geometry/"known.tsv").read_bytes().splitlines()}
    fixed={tuple(map(int,l.split())) for l in (a.geometry.parent/"classes/bare.txt").read_bytes().splitlines()}
    supports={}
    for m,r in json.loads((a.geometry/"all-native-meeting-lines.json").read_bytes())["native_marks"].items():
        pairs=set(map(tuple,r["original_signed_cells"]));assert pairs<=fixed and len({t for d,t in pairs})==1
        hole=rep[next(iter(pairs))[1]];supports[int(m)]={hole}|{d for d,t in pairs}
    raw=a.rows.read_bytes();assert sha(raw)=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    starting={};bank=collections.defaultdict(set)
    for m,i,*c in struct.iter_unpack("<BH26H",raw):
        ix=m*8192+i
        if not bit(native,ix):continue
        starting[ix]={canon(d,t) for d,t in zip(c[::2],c[1::2])}
        for k in starting[ix]:bank[m,k].add(i)
    def path(orig,target):
        parents={v:-1 for v in orig|axioms};queue=collections.deque(sorted(parents))
        while queue and target not in parents:
            u=queue.popleft()
            for v in sorted(adj.get(u,())):
                if v not in parents:parents[v]=u;queue.append(v)
        assert target in parents;flow=[target]
        while parents[flow[-1]]>=0:flow.append(parents[flow[-1]])
        flow.reverse()
        assert flow[0] in orig|axioms and all(v in adj[u] for u,v in zip(flow,flow[1:]))
        return flow
    signed_paths={};native_paths={};carrier_sets={}
    for step in q["iterations"]:
        signed_roots={int(k):v for k,v in step["horn_signed"].items()};bad_rows={int(k):v for k,v in step["removed_native"].items()}
        last={int(k):v for k,v in step["compulsory_carrier"].items()}
        for k,(reason,v) in signed_roots.items():
            assert reason=="refuted" and bit(cube,v) and not bit(cube,k)
            signed_paths[k]=path({k},v)
        for ix,(reason,v) in bad_rows.items():
            assert reason=="refuted" and bit(cube,v) and bit(native,ix)
            native_paths[ix]=path(starting[ix],v)
        for ix in bad_rows:native[ix>>3]&=~(1<<(ix%8))
        for k,(m,ids) in last.items():
            d,t=divmod(k,N);U=arms(d,t)|{rep[t]}
            assert len(U)==4 and U & supports[m] and bank[m,k]==set(ids) and ids
            assert all(not bit(native,8192*m+i) for i in ids)
            carrier_sets[k]=[m,ids]
        for k in set(signed_roots)|set(last):
            d,t=divmod(k,N);assert not bit(cube,k)
            for x in arms(d,t):i=N*x+t;cube[i>>3]|=1<<(i%8)
    assert bytes(cube)==decode(q["bitmask_zlib_base64"]) and sha(cube)==q["bitmask_sha256"]
    assert bytes(native)==decode(q["native_zlib_base64"]) and sha(native)==q["native_sha256"]
    out=dict(qualified_long_paths=signed_paths,native_row_paths=native_paths,compulsory_carriers=carrier_sets,
        verified_long_root_count=len(signed_paths),verified_row_count=len(native_paths),verified_last_carrier_roots=len(carrier_sets),
        physical_signed_edges=sum(len(p)-1 for p in [*signed_paths.values(),*native_paths.values()]),mask_sha256=sha(cube),native_sha256=sha(native),signed_cells=sum(b.bit_count() for b in cube),native_rows=sum(b.bit_count() for b in native))
    a.out.write_text(json.dumps(out,separators=(",",":"))+"\n");print({k:v for k,v in out.items() if k not in ("qualified_long_paths","native_row_paths","compulsory_carriers")})
if __name__=="__main__":main()
