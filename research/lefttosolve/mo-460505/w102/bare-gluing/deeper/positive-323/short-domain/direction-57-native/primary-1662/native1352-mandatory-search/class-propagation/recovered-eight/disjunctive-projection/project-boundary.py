"""Project the necessary original-mark alternatives onto single physical signed lines.

The original signed rows certify complete translation-invariant vector planes.
A common direction of two distinct vector planes is short. The short directions
in every completion form a projective cap. No new native descendants are tried.
"""
import argparse, base64, hashlib, json, struct, zlib
from collections import Counter, defaultdict
from pathlib import Path

N=2187
def plus_small(x,y):
    return sum(((x//3**j+y//3**j)%3)*3**j for j in range(4))
low=[[plus_small(x,y) for y in range(81)] for x in range(81)]
def add(x,y): return low[x%81][y%81]+81*low[x//81][y//81]
neg=[add(x,x) for x in range(N)]
rep=[min(x,neg[x]) for x in range(N)]
dirs=[d for d in range(1,N) if d==rep[d]]
def digest(b): return hashlib.sha256(b).hexdigest()
def masked(a,i): return a[i//8]>>(i%8)&1
def signed_families(cells):
    return {min(rep[d],rep[add(d,t)],rep[add(d,neg[t])])*N+t for d,t in cells}
def nonshort_cap(points):
    out=set()
    for a in points:
        for b in points:
            if a!=b: out.update((rep[add(a,b)],rep[add(a,neg[b])]))
    assert not out.intersection(points)
    return out
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for a in ('models','authorized','bare','conditional','absolute','boundary','output'): p.add_argument(a,type=Path)
    a=p.parse_args()
    boundary=json.loads(a.boundary.read_bytes()); doc=boundary['coverage']; fixed=dict(boundary['condition']['cells'])
    condit=base64.b64decode(a.conditional.read_bytes()); absolute=json.loads(a.absolute.read_bytes())
    assert digest(condit)==doc['mask_sha256']=='6418048cb254e94fe14b58559f503a1b0d76f78b4e093121ff32b22599a44e51'
    ab=zlib.decompress(base64.b64decode(absolute['bitmask_zlib_base64']))
    assert digest(ab)==absolute['bitmask_sha256']=='a516d505515db974d815311e085cc85208feb9bef5757a54aeefe25908285b8c'
    before=bytes(x|y for x,y in zip(condit,ab)); after=bytearray(before)
    assert len(condit)==len(ab)==(N*N+7)//8
    addrow=lambda axis,t:axis*N+t
    auth=a.authorized.read_bytes(); nativebits=bytearray(36*1024)
    for line in auth.splitlines():
        m,j=map(int,line.split()); index=m*8192+j; nativebits[index//8]|=1<<(index%8)
    assert digest(nativebits)=='f22d3c5c3fe7215552c637a60a843391e68ece893dd71835346b8339ac349fa1'
    ids={j for m,j in map(lambda l:map(int,l.split()),auth.splitlines()) if m==19}; assert len(ids)==226
    bit={j:1<<i for i,j in enumerate(sorted(ids))}
    occ=[0]*N; lon=[0]*N; supports=defaultdict(int); cap_ban=[0]*N
    prior=a.bare.read_bytes(); assert digest(prior)=='797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635'
    known=dict(tuple(map(int,l.split())) for l in prior.splitlines()); assert len(known)==109
    known.update(fixed); baseline_short={d for d,t in known.items() if not t}
    assert len(baseline_short)==5
    models=a.models.read_bytes(); assert digest(models)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    actual={}
    for m,j,*pairs in struct.iter_unpack('<BH'+'HH'*13,models):
        if m!=19 or j not in ids: continue
        row=dict(zip(pairs[::2],pairs[1::2])); actual[j]=row
        for d,t in row.items():
            occ[d]|=bit[j]
            if t: lon[d]|=bit[j]
            supports[addrow(d,t)]|=bit[j]
        for d in nonshort_cap(baseline_short|{u for u,v in row.items() if not v}): cap_ban[d]|=bit[j]
    assert set(actual)==ids
    for row in boundary['alternatives']: assert actual[row['id']]==dict(row['cells'])
    base=sum(bit.values()); old131=sum(bit[j] for j in doc['old131'])
    r15=sum(bit[j] for j in doc['open_compulsory_cases'])
    r23=r15|sum(bit[j] for j in (2226,2228,2087,4149,4151,503,504,693))
    stages=[('initial_226',base),('initial_131',old131),('previous_23',r23),('current_15',r15)]
    counts=Counter(); data=[]; keep=set()
    for d in dirs:
        for t in range(N):
            if t:
                arms=(d,rep[add(d,t)],rep[add(d,neg[t])])
                if d!=min(arms) or 0 in arms or len(set(arms))!=3: continue
            else: arms=(d,)
            if any((u in known and known[u]!=t) or masked(before,addrow(u,t)) for u in arms): continue
            if not t and d in nonshort_baseline: continue
            if t and rep[t] in fixed and fixed[rep[t]] and any(fixed.get(u)!=t for u in arms): continue
            k=addrow(d,t); candidates=base
            if t:
                for u in arms: candidates &= (~occ[u])|supports.get(addrow(u,t),0)
                # A nonshort hole in the chosen native plane forces the long
                # family's entire vector carrier to be that very native plane.
                candidates &= (~lon[rep[t]])|supports.get(k,0)
            else:
                candidates &= ~(lon[d]|cap_ban[d])
            if candidates&r15: continue
            for label,bits in stages:
                if not candidates&bits: break
            counts[(label,'long' if t else 'short')]+=1
            keep.add(k); data.append([k,label])
            for u in arms: z=addrow(u,t); after[z//8]|=1<<(z%8)
    out=dict(scope='D393=1865 on the bare specimen 323, equivalently original native 7#1352. All 15 still-reserved original rows are allowed alternatives here.',source_665484=absolute['bitmask_sha256'],source_1553937=doc['mask_sha256'],before_bits=sum(x.bit_count() for x in before),before_sha256=digest(before),after_bits=sum(x.bit_count() for x in after),after_sha256=digest(after),counts={k+':'+j:v for (k,j),v in counts.items()},families=data,raw_bitmask_zlib_base64=base64.b64encode(zlib.compress(after,9)).decode())
    a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print({k:v for k,v in out.items() if k not in ('families','raw_bitmask_zlib_base64')})
if __name__=='__main__':
    nonshort_baseline=nonshort_cap({1,904,928,997,1045})
    main()
