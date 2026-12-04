"""Finite-field linear signatures of one strict character, with cross-prime relations."""
from collections import Counter
from contextlib import redirect_stdout
from itertools import permutations
from pathlib import Path
import io,json,runpy,sys

HERE=Path(__file__).resolve().parent
OLD=HERE.parent/'ratio2-steinberg-arithmetic'
sys.path.insert(0,str(OLD))
from verify import cycle_type, records
with redirect_stdout(io.StringIO()):
    actions=runpy.run_path(str(OLD/'projected-transfer/verify_orbit.py'))
T,U,ACT=(actions[k] for k in ('T','U','acts'))


def orbits(permutation):
    rest=set(range(len(permutation))); out=[]
    while rest:
        pos=min(rest); mask=0
        while pos in rest:
            rest.remove(pos);mask|=1<<pos;pos=permutation[pos]
        out.append(mask)
    return tuple(sorted(out))


def transform(source,target,cor):
    out=[]
    for orbit in target:
        values=set()
        for pos,row in enumerate(cor):
            if not (orbit>>pos)&1: continue
            mask=0
            for j,s in enumerate(source):
                mult,rem=divmod(orbit.bit_count()*(s&row).bit_count(),s.bit_count())
                assert not rem
                mask|=(mult%2)<<j
            values.add(mask)
        assert len(values)==1
        out.append(values.pop())
    return out


def pivots(rows):
    base={}
    for x in rows:
        while x and x.bit_length() in base: x^=base[x.bit_length()]
        if x: base[x.bit_length()]=x
    return base


def remainder(x,base):
    keep=0
    while x:
        k=x.bit_length()
        if k in base: x^=base[k]
        else: bit=1<<(k-1); keep|=bit; x^=bit
    return keep


def combine(mask,rows):
    out=0
    for i,v in enumerate(rows):
        if mask>>i&1: out^=v
    return out


def evaluate(mask,rows):
    return sum(((mask&r).bit_count()%2)<<j for j,r in enumerate(rows))


def fixed(ms,tar,offset=0):
    forward=transform(ms,tar,T);rev=transform(tar,ms,U)
    e=[combine(v,forward) for v in rev]; eq=pivots([r^(1<<i) for i,r in enumerate(e)])
    basis=[]
    for i in range(len(ms)):
        if i+1 in eq: continue
        x=1<<i
        for k,r in sorted(eq.items()):
            if (x&r).bit_count()%2: x|=1<<(k-1)
        assert evaluate(x,e)==x
        basis.append(x)
    image=[evaluate(x,forward) for x in basis]
    make=lambda vs,n:[sum(((v>>j)&1)<<(k+offset) for k,v in enumerate(vs)) for j in range(n)]
    return make(basis,len(ms)),[(w,h.bit_count()) for w,h in zip(make(image,len(tar)),tar,strict=True)],len(basis)


def patterns(rows):
    base={}; masks=[]
    for x,f in rows:
        acc=0
        while x and x.bit_length() in base:
            w,b=base[x.bit_length()];x^=w;acc^=b
        if x:
            v=1<<len(base);base[x.bit_length()]=x,v;acc^=v
        masks.append((acc,f))
    # Compress binary columns only after preserving all F_2-linear relations.
    fs=sorted({f for _,f in masks}); out=set()
    grouped=[(m,fs.index(f)) for m,f in masks]
    for z in range(1<<len(base)):
        sig=[0]*len(fs)
        for x,j in grouped: sig[j]+=1-2*((x&z).bit_count()%2)
        out.add(tuple(sig))
    return fs,out


def setup():
    choices={};reps={}
    for g,(a,m,_) in zip(permutations(range(6)),ACT,strict=True):
        ms,tar=orbits(a),orbits(m)
        assert choices.setdefault(ms,tar)==tar
        reps[cycle_type(g)]=ms,tar
    default={g:patterns(fixed(ms,tar)[1]) for g,(ms,tar) in reps.items()}
    local={};target={}; offset=0
    for line in (HERE/'labels.jsonl').read_text().splitlines():
        p,ms=json.loads(line);tar=choices[tuple(sorted(ms))];src,rows,size=fixed(ms,tar,offset)
        local[p]=src;target[p]=rows;offset+=size
    norms=[json.loads(line) for line in (HERE/'principals.jsonl').read_text().splitlines()]
    eq=[0]*len(norms); observed=[Counter() for _ in norms]
    labs=dict(map(json.loads,(HERE/'labels.jsonl').read_text().splitlines()))
    for line in (HERE/'valuations.jsonl').read_text().splitlines():
        p,j,f,entries=json.loads(line)
        assert labs[p][j-1].bit_count()==f
        for i,v in entries:
            assert v>0
            observed[i][p]+=f*v
            if v%2:eq[i]^=local[p][j-1]
    assert all({p:e for p,e in r[2]}==c for r,c in zip(norms,observed,strict=True))
    base=pivots(eq)
    assert len(base)==len(norms)==1426
    specific={p:patterns([(remainder(x,base),f) for x,f in rows]) for p,rows in target.items()}
    profile={'independent_principal_relations':len(base),'labelled_source_primes':len(local),'local_source_dimension':offset}
    return default,specific,profile
