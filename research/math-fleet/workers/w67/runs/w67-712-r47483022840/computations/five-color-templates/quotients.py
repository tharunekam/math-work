"""Test whether identification of two colors preserves tetrahedron-freeness."""
from itertools import combinations, combinations_with_replacement
def collapse(mask,n=5):
    words=[s for s in combinations_with_replacement(range(n),3) if s[0]!=s[2]]
    edges=[s for i,s in enumerate(words) if mask>>i&1]
    smaller=[s for s in combinations_with_replacement(range(n-1),3) if s[0]!=s[2]]
    quads=list(combinations_with_replacement(range(n-1),4))
    for a,b in combinations(range(n),2):
        ren=[a if i==b else i-(i>b) for i in range(n)]
        image={tuple(sorted(ren[k] for k in e)) for e in edges}
        if not image<=set(smaller):continue
        if any(set(combinations(q,3))<=image for q in quads):continue
        return a,b,sum(1<<smaller.index(t) for t in image)
    return None
if __name__=='__main__':
    from pathlib import Path
    import json,sys
    doc=json.loads(Path(sys.argv[1]).read_bytes())
    found={};unresolved=[]
    for code,mask in doc['unresolved']:
        cert=collapse(mask)
        if cert is None:unresolved.append([code,mask])
        else:found[mask]=cert
    Path(sys.argv[2]).write_text(json.dumps({'quotients':found,'unresolved':unresolved},separators=(',',':')))
    print(len(found),'valid four-color quotient(s);',len(unresolved),'remaining')
