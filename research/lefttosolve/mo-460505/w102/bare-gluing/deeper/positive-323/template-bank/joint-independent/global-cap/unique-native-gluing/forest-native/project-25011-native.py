"""Project the complete 25,011 signed membership conflicts through the 59,984 native rows.

Run in the directory containing the prior 59,984-row binary, the 206 triangle clauses,
the 9,108 prior clauses, the 412-clause native consequence output and the six original
36-byte geometric record shards. Output separates intrinsic row losses, conditional row
losses, and globally impossible single signed families. Only nonzero families on an
original marked nonshort direction are projected from empty native carrier domains.
"""
from pathlib import Path
from hashlib import sha256
from functools import lru_cache
from collections import defaultdict
from struct import Struct
from itertools import combinations
import json,zlib,base64,sys

N=2187
def load(p):return json.loads(Path(p).read_bytes())
def hash(b):return sha256(b).hexdigest()
def decomp(s):return zlib.decompress(base64.b64decode(s,validate=True))
neg=[0]*N
for x in range(1,N):neg[x]=(-x%3)+3*neg[x//3]
@lru_cache(maxsize=30000)
def add(a,b):
    q=0
    for n in (1,3,9,27,81,243,729):
        q+=n*((a//n+b//n)%3)
    return q
def arms(d,t):
    p=[d,add(d,t),add(d,neg[t])]
    return frozenset(min(x,neg[x]) for x in p)
def cell(d,t):return N*min(arms(d,t))+t
def native_base(j):
    c=j['catalogue'];x=[3*int(''.join(map(str,r)),3) for r in c['rows']]
    base={N};marks=[]
    for a,b,h in c['specification']:
        q=[x[a]+c['phases'][a],x[b]+c['phases'][b],x[h]+(c['phases'][h]+1)%3]
        d=add(q[0],neg[q[1]]);t=add(q[2],add(q[0],q[1]));base.add(cell(d,t))
        M=arms(d,t)|{min(t,neg[t])};assert len(M)==4;marks.append(M)
    assert len(base)==37 and len(set.union(*(set(M) for M in marks)))==144
    return base,marks

def main():
    rowfile,trianglefile,priorfile,derivedfile,sharddir,maskfile,output=sys.argv[1:]
    sharddir=Path(sharddir)
    raw=Path(rowfile).read_bytes();assert hash(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    tr=load(trianglefile);prior=load(priorfile);derived=load(derivedfile);absolute=load(maskfile)
    signed=None
    for k in ['bitmask_zlib_base64','global_zlib_base64','zlib_base64','signed_zlib_base64','mask_zlib_base64']:
        if k in absolute:signed=bytearray(decomp(absolute[k]));break
    if signed is None:raise ValueError(list(absolute))
    assert hash(signed)=='0f6e4906d2b0864c35d95f556b7b3e3f78f98ac56cde728d8d2d8940d532dc70'
    dw=decomp(derived['binary_zlib_base64']);assert hash(dw)=='e964edbabc5792a5e409cd24b632e691d1300da589ee85300a9b26e05511b8b2'
    rec=Struct('<3I12H');offset=0;new=[];whole=sha256()
    for f in sorted(sharddir.glob('physical-*.json')):
        b=load(f);p=decomp(b['zlib_base64']);whole.update(p);assert hash(p)==b['raw_sha256'] and len(p)==b['raw_bytes'] and b['first_record']==offset
        for a,h,c,*facts in rec.iter_unpack(p):new.append(frozenset([a,h]))
        offset=b['past_last_record'];assert offset==len(new)
    assert offset==25011 and whole.hexdigest()==b['full_sha256'] and len(set(new))==25011
    clauses=list(new);clauses.extend(frozenset(r['cells']) for r in tr['records'])
    clauses.extend(frozenset(c) for k in ('older_8453','physical_471','carrier_184') for c in prior[k])
    clauses.extend(frozenset(row[:2]) for row in json.loads(dw))
    bylit=defaultdict(list);by2=defaultdict(dict)
    for ci,c in enumerate(clauses):
        lit=min(c)
        if len(c)==2:by2[lit].setdefault(max(c),ci)
        else:bylit[lit].append((c,ci))
    def hit(L):
        for v in L:
            for w in L:
                if w>v and (i:=by2[v].get(w)) is not None:return i
            for c,i in bylit.get(v,()):
                if c<=L:return i
        return None
    base,marks=native_base(tr);rows=[];ids=[];owners={};index={}
    for s,i,*pair in Struct('<BH'+'HH'*13).iter_unpack(raw):
        profile=frozenset(cell(d,t) for d,t in zip(pair[::2],pair[1::2]))-base
        assert len(profile)==6 and not(set(pair[::2]).isdisjoint(marks[s]))
        for k in profile:
            d,t=divmod(k,N)
            if t:
                assert owners.setdefault(k,s)==s and (arms(d,t)|{min(t,neg[t])})&marks[s]
        index[s,i]=len(rows);rows.append(profile);ids.append([s,i])
    assert len(rows)==59984
    live=set(range(len(rows)));absent={};steps=[]
    def mask(k):return bool(signed[k//8]>>(k%8)&1)
    def mk_reason(L):
        h=hit(L)
        if h is not None:return ['clause',h,sorted(clauses[h])]
        for k in L:
            if mask(k) or k in absent:return ['forbidden',k]
        return None
    while True:
        carriers=defaultdict(list)
        for i in live:
            for k in rows[i]:
                if k in owners:carriers[k].append(i)
        implications={}
        for k,ix in carriers.items():
            common=set(rows[ix[0]])
            for it in ix[1:]:common.intersection_update(rows[it])
            implications[k]=common-{k}
        @lru_cache(maxsize=None)
        def entail(k):
            visited={k};q=[k]
            for a in q:
                for v in implications.get(a,()):
                    if v not in visited:visited.add(v);q.append(v)
            return frozenset(visited)
        eliminated={};signs={}
        for k in sorted(owners):
            if k in absent or mask(k):continue
            if not carriers[k]:signs[k]=['all_native_carriers_eliminated',owners[k]]
            else:
                why=mk_reason(entail(k))
                if why:signs[k]=why
        for i in sorted(live):
            direct=mk_reason(rows[i]);L=frozenset.union(*(entail(k) for k in rows[i]))
            why=direct or mk_reason(L)
            if why:eliminated[i]=[ids[i],bool(direct),why]
        if not eliminated and not signs:break
        steps.append({'rows':list(eliminated.values()),'signed_families':sorted(signs.items())})
        live.difference_update(eliminated)
        absent.update(signs)
        print('round',len(steps),len(eliminated),len(signs),flush=True)
    newbits=[]
    for k in sorted(absent):
        d,t=divmod(k,N)
        assert t and k==cell(d,t)
        for v in sorted(arms(d,t)):
            h=v*N+t
            if not mask(h):signed[h//8]|=1<<(h%8);newbits.append([v,t])
    survivors=[0]*36
    for i in live:survivors[ids[i][0]]+=1
    oldor=set.union(*(set(q) for q in rows));newor=set.union(*(set(rows[i]) for i in live))
    lost=sorted(oldor-newor)
    proof={'specimen':323,'scope':'All 59,984 signed native rows of the prior bare bank. At each stage the individual antecendent of a nonzero family forces the unique vector host on the marked nonshort support met by its projective line. Whole signed carrier sets justify intersection consequences. Each source binary is an unconditional forbidden conjunction.','native_input':'29404cd6ed5e1e34980068ddb9c6af26f12ac82e','membership_source':'c88eacd1f87d4e6d3bf56e4ea158d514b623218c','prior_binaries':'813e25e92770cf9c6435b8c7f93145503aa6f668','clauses25011_raw_sha256':whole.hexdigest(),'clause_index_schema':'First 25011 indices use original packed physical shard order; 206 triangle clauses follow; then the original 8453,471,184 in order; then the 28955 recorded native pairs.','initial_rows':len(rows),'remaining_rows':len(live),'remaining_by_support':survivors,'excluded_native_ids':[ids[i] for i in sorted(set(range(len(rows)))-live)],'stages':steps,'initial_absolute_mask':638208,'initial_mask_receipt':'3ab1a3474ce15feec8e5ad9e29f5f8e748e39f05','global_signed_orbits':sorted(absent),'new_absolute_cells':newbits,'final_absolute_count':sum(b.bit_count() for b in signed),'absolute_mask_sha256':hash(signed),'lost_canonical_native_labels':lost}
    Path(output).write_text(json.dumps(proof,separators=(',',':'))+'\n')
    print(len(live),len(absent),len(newbits),proof['final_absolute_count'],proof['absolute_mask_sha256'],flush=True)
if __name__=='__main__':main()
