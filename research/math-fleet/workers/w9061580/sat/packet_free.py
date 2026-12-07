"""Check the certificate for arbitrary two-colourings of triples on fifteen ordered points."""
import base64
import hashlib
import json
import struct
from itertools import combinations
from pathlib import Path


def base(n):
    points = range(n)
    triples = {t:i for i,t in enumerate(combinations(points,3),1)}
    ends = [p for p in combinations(points,2) if p[1]-p[0]>=3]
    flags = {p:len(triples)+i for i,p in enumerate(ends,1)}
    clauses = [None]
    for a,b,c,d in combinations(points,4):
        x,y,f = triples[a,b,c],triples[b,c,d],flags[a,d]
        clauses += [frozenset((-x,-y,f)), frozenset((x,y,-f))]
    for seq in combinations(points,5):
        chain = [triples[seq[i:i+3]] for i in range(3)]
        clauses += [frozenset(chain),frozenset(-lit for lit in chain)]
    clauses.append(frozenset((1,)))
    return clauses


def check():
    name = Path(__file__).parent/"h1-15-fixed-small-packet-free.res.b64"
    raw = base64.b64decode(name.read_bytes().strip(),validate=True)
    clauses = base(15)
    initial = len(clauses)-1
    off = refs = weakening = 0
    while off < len(raw):
        p,w = raw[off:off+2]
        assert p>0
        off+=2
        words = struct.unpack_from("<"+"H"*(p+w),raw,off)
        off+=2*(p+w)
        assert all(0<i<len(clauses) for i in words[:p])
        c = clauses[words[0]]
        for i in words[1:p]:
            right=clauses[i]
            pivots=[x for x in right if -x in c]
            assert len(pivots)==1
            x=pivots[0]
            c=(c-{-x}) | (right-{x})
        for word in words[p:]:
            variable=word//2
            assert 1<=variable<=533
            c=c|{-variable if word%2 else variable}
        clauses.append(c)
        refs+=p
        weakening+=w
    assert off==len(raw) and not clauses[-1] and len(clauses)==18465
    return dict(initial_clauses=initial, derived_clauses=len(clauses)-1-initial,
                parent_refs=refs,weakening_literals=weakening,final_id=len(clauses)-1,
                final_clause=[],raw_bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())


if __name__=="__main__":
    print(json.dumps(check(),sort_keys=True))
