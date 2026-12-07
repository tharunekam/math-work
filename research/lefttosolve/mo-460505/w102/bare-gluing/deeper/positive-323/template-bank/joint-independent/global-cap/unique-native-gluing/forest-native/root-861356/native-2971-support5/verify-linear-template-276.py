"""Replay all transported four-orbit obstructions directly in F3^7."""
import hashlib
import json
import sys
from pathlib import Path


def digits(x):
    return [(x // 3**i) % 3 for i in range(7)]


def combine(x, y, c=1):
    return sum(3**i * ((a + c*b) % 3) for i, (a,b) in enumerate(zip(digits(x), digits(y))))


def rep(axis):
    return min(axis, combine(0, axis, -1))


def arms(d,t):
    return sorted(set(rep(x) for x in (d, combine(d,t), combine(d,t,-1))))


def native_rules():
    rows = ['010000','000010','211222','001000','100000','011111','000000','000100','000001']
    phases = [2,2,0,2,0,1,0,0,1]
    triples = '018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split()
    table = {1:0}
    for triple in triples:
        p = [3*int(rows[i],3) + (phases[i] + int(j==2)) % 3 for j,i in enumerate(map(int,triple))]
        t = combine(combine(*p[:2]),p[2])
        for j in range(3):
            a = rep(combine(p[j],p[(j+1)%3],-1))
            assert a not in table
            table[a] = t
    assert len(table)==109
    return table


def transform(p,lifts):
    image=0
    for i in reversed(range(7)):
        if lifts[i]:
            c=(p//3**i)%3
            assert (lifts[i]//3**i)==1
            image=combine(image,lifts[i+7],c)
            p=combine(p,lifts[i],-c)
    assert p==0
    return image


def verify(path):
    record=json.loads(path.read_bytes())
    native=native_rules()
    template=record['template']
    seen=set()
    hist={}
    steps=0
    for a,b,omitted,matrix in record['rows']:
        assert a<b and (a,b) not in seen
        seen.add((a,b))
        def at(p):
            return transform(p,matrix)
        known=dict(native)
        for code in (a,b):
            d,t=divmod(code,2187)
            axes=arms(d,t)
            assert axes[0]==d and len(axes)==3
            for k in axes:
                assert k not in known or known[k]==t
                known[k]=t
        assumed=[]
        for i,(d,t) in enumerate(template['required_native'] + [template['forbidden']]):
            domain=known if i==omitted or i==4 else native
            moved=arms(at(d),at(t))
            assert all(domain.get(k)==at(t) for k in moved)
            if domain is known:
                assumed.append(2187*moved[0]+at(t))
        assert sorted(assumed)==[a,b]
        S={at(p) for p in template['seed']}
        assert len(S)==3
        for x,y,_,_,z in template['trace']:
            u,v,w=map(at,(x,y,z))
            assert u in S and v in S and u!=v and w not in S
            d=rep(combine(u,v,-1))
            assert known[d]==combine(combine(u,v),w)
            S.add(w)
            steps+=1
        assert len(S)==28
        hist[omitted]=hist.get(omitted,0)+1
    print(json.dumps(dict(verified_pairs=len(seen),signed_joins=steps,template_omission_counts=hist,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest()),sort_keys=True))


if __name__=='__main__':
    verify(Path(sys.argv[1] if len(sys.argv)>1 else 'linear-template-276.json'))
