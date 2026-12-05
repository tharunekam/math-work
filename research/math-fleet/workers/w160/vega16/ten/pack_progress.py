"""Merge and recheck rational mixture bounds, preferring the most complete proof for each root."""
from pathlib import Path
import hashlib, json
from fractions import Fraction
from compact import P,verify,simplex,convert,SCALE
def open_fraction(tree):
    if 'policies' in tree:return Fraction(0)
    if 'children' not in tree:return Fraction(1)
    return sum(open_fraction(t) for t in tree['children'])/2

def pack():
    from endpoint import H,D
    from mixtures import CELLS
    out={}
    for src in sorted(P.glob('checkpoint-*.json')):
        if src.name.endswith('-receipt.json'):continue
        for k,tree in json.loads(src.read_text()).items():
            verify(int(k),tree)
            if k not in out or open_fraction(tree)<open_fraction(out[k]):out[k]=tree
    directFiles=sorted(P.glob('mixed-*.json'))+[q for q in (P/'direct-mixtures.json',P/'extended.json') if q.exists()]
    for src in directFiles:
        for key,choices in json.loads(src.read_text()).items():
            if choices is None:continue
            sid=int(key);cell=CELLS[sid]
            raw={'policies':[[b,[(H[j][h]*(SCALE//D)).tolist() for j,h in zip(cell,hs)]] for b,hs in choices]}
            r=convert(simplex(sid),raw,True)
            assert verify(sid,r)[1]==0
            out[key]=r
    for src in sorted(P.glob('adaptive-*.json'))+sorted(P.glob('deep-*.json')):
        for key,tree in json.loads(src.read_text()).items():
            sid=int(key);score=verify(sid,tree)
            if key not in out or open_fraction(tree)<open_fraction(out[key]):out[key]=tree
    return out
def write(root):
    out=pack()
    wire=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n'
    rows=[verify(int(k),v) for k,v in out.items()]
    stats={'simplices':1006,'completeRoots':sum(v[1]==0 for v in rows),'partialRoots':sum(v[1]>0 for v in rows),
           'untouchedRoots':1006-len(out),'completeLeaves':sum(v[0] for v in rows),'unresolvedLeavesOfVisitedRoots':sum(v[1] for v in rows),
           'policies':sum(v[2] for v in rows),'integerBounds':sum(v[3] for v in rows),
           'sha256':hashlib.sha256(wire.encode()).hexdigest()}
    (P/(root+'.json')).write_text(wire)
    (P/(root+'-receipt.json')).write_text(json.dumps(stats,indent=2)+'\n')
    print(stats,flush=True)
if __name__=='__main__':
    import sys
    write(sys.argv[1] if len(sys.argv)>1 else 'checked-progress')
