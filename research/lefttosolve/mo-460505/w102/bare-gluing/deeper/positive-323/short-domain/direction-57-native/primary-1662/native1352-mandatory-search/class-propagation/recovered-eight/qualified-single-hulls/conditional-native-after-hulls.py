"""Restrict the previously certified compulsory native banks without choosing another host."""
import argparse,base64,collections,hashlib,itertools,json,struct,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
base=Path(__file__).resolve().parent
g=SourceFileLoader('field',str(base/'project-boundary.py')).load_module()
def hashedmask(data,field,expected):
    out=zlib.decompress(base64.b64decode(data[field]));assert g.digest(out)==expected
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('native59415',type=Path);args=p.parse_args()
    loaded=json.loads(args.native59415.read_bytes()); roster=hashedmask(loaded,'native_zlib_base64','46ca4d5f9cd0fcc9ad35c2f665b99c5cc0357a6a9f35229f41cfa2ba05c7a3f0')
    assert sum(b.bit_count() for b in roster)==59415
    initial=(base/'signed-1559184.bin').read_bytes();assert g.digest(initial)=='e1eec3dfea67472965a0001902cbd9e03f80cdec8a14aa44a6cecd5946d50590'
    now=hashedmask(json.loads((base/'verified-single-hulls/all-3481.json').read_bytes()),'bitmask_zlib_base64','908b4dcb695f0d82466c53f4465ebd2d64f9d7842787b1d47d15b0cf5cf889a4')
    rows=(base.parent/'classes/rows.bin').read_bytes();assert g.digest(rows)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    allowed={tuple(map(int,l.split())) for l in (base.parent/'classes/authorized.tsv').read_bytes().splitlines()}
    candidates=json.loads((base/'15-native-boundary.json').read_bytes()); held={q['id'] for q in candidates['alternatives']}
    source=list(struct.iter_unpack('<BH26H',rows))
    bare=dict(tuple(map(int,l.split())) for l in (base.parent/'classes/bare.txt').read_bytes().splitlines())
    catalog=[set() for _ in range(36)]
    for m,j,*v in source:
        if catalog[m]:continue
        native={(q,t) for q,t in zip(v[::2],v[1::2]) if t and bare.get(q)==t}
        if len(native)==3 and len({t for _,t in native})==1:
            catalog[m]={q for q,_ in native}|{g.rep[next(iter(native))[1]]}
    assert all(len(v)==4 for v in catalog)
    # Each original support consists of the 3 actual occupied directions of its long orbit
    # and the unoccupied hole. Verify that every candidate contains the same projective line.
    for m,j,*v in source:
        assert catalog[m] <= set(v[::2])
    banks=[collections.defaultdict(set) for _ in range(36)]
    before=collections.Counter();after=collections.Counter();dropped=[]; retained=[]
    domains=[[] for _ in range(36)]
    for m,j,*v in source:
        if (m,j) not in allowed or not g.masked(roster,8192*m+j) or (m==19 and j not in held):continue
        cells=list(zip(v[::2],v[1::2]))
        if any(g.masked(initial,g.N*q+t) for q,t in cells):continue
        before[m]+=1;keys=g.signed_families(cells)
        blocked=sorted(k for k in keys if g.masked(now,k))
        if blocked:dropped.append([m,j,blocked]);continue
        after[m]+=1;retained.append((m,j));domains[m].append((j,keys))
    assert len(domains[19])==15
    new=bytearray(now);exclusive=[]
    for k in sorted({k for _,_,ks in dropped for k in ks}):
        assert g.masked(now,k)
    # Exhaust all line sums represented before, checking the uniqueness of the compulsory
    # vector host at a nonshort point of the original projective line (including its hole).
    hits_by_key=collections.defaultdict(set)
    for m,j,*v in source:
        if (m,j) not in allowed or not g.masked(roster,8192*m+j) or (m==19 and j not in held):continue
        if any(g.masked(initial,q*g.N+t) for q,t in zip(v[::2],v[1::2])):continue
        for k in g.signed_families(zip(v[::2],v[1::2])):
            hits_by_key[m,k].add(j)
    keep=set(retained)
    for (m,k),old in sorted(hits_by_key.items()):
        d,t=divmod(k,g.N)
        if not t or g.masked(now,k) or any((m,j) in keep for j in old):continue
        arms={d,g.rep[g.add(d,t)],g.rep[g.add(d,g.neg[t])]};support=arms|{g.rep[t]}; meet=sorted(support & catalog[m])
        if not meet:continue
        assert len(arms)==3 and len(support)==4
        if any(g.masked(new,q*g.N+t) for q in arms):continue
        exclusive.append(dict(key=k,mark=m,projective_meet=meet,earlier_carriers=sorted(old)))
        for q in arms:
            i=q*g.N+t;new[i//8]|=1<<(i%8)
    bits=bytearray(36*1024)
    for m,j in retained:
        i=8192*m+j;bits[i//8]|=1<<(i%8)
    native_count=sum(after.values())
    out=dict(condition='Native 7#1352, no second host chosen',global_native59415_sha256=g.digest(roster),prior=g.digest(initial),signed_input=g.digest(now),prior_counts=[before[m] for m in range(36)],signed_counts=[after[m] for m in range(36)],removed=dropped,native_survivors=native_count,native_sha256=g.digest(bits),native_zlib_base64=base64.b64encode(zlib.compress(bits,9)).decode(),additional_complete_long_families=exclusive,updated_cells=sum(v.bit_count() for v in new),bitmask_sha256=g.digest(new),bitmask_zlib_base64=base64.b64encode(zlib.compress(new,9)).decode())
    (base/'native-after-single-hulls.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('prior',sum(before.values()),'current',native_count,'lost',len(dropped),'last carrier',len(exclusive),'total',out['updated_cells'],'min',min(after.values()))
if __name__=='__main__':main()
