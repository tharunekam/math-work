"""Recheck every learned clause directly against the point-pair indices, templates and CNF."""
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys
from pysat.solvers import Cadical195
from sparse_root_certificate import initial,U,E,lut,var
def verify(path,model_file):
    bank=json.loads(gzip.decompress(path.read_bytes())); root=tuple(bank['root']);q=bank['q']
    template={int(n):(tag,int(k),tuple(map(int,w))) for n,tag,k,w in (z.split() for z in model_file.read_text().splitlines())}
    assert len(root)==15 and 0<=q<4
    assert any(tag=='K' and k==6 and w==root for tag,k,w in template.values())
    idx=lambda i,j:E.index((min(i,j),max(i,j)))
    old=dict(zip((e for e in range(36) if e not in lut),root))
    cnf=initial(root,q)
    hist={};seen=set()
    for row in bank['entries']:
        edges=dict(old);cube=tuple(tuple(pair) for pair in row['cube']);assert cube not in seen; seen.add(cube)
        for e,c in cube:
            assert e in lut and e not in edges and 0<=c<5
            edges[e]=c
        kind=row['tag'];v=row['sites'];colours=row['colours']
        assert len(set(v))==len(v) and all(0<=i<9 for i in v)
        if kind==-1:
            assert len(v)==5
            for center in v[:2]:
                assert len({edges[idx(center,i)] for i in v[2:]})==1
        else:
            tag,k,w=template[kind]
            assert tag=='F' and len(v)==k
            assert len(colours)==len(set(colours))==4 and all(0<=c<5 for c in colours)
            for (i,j),c in zip(itertools.combinations(range(k),2),w,strict=True):
                assert edges[idx(v[i],v[j])]==colours[c]
        hist[kind]=1+hist.get(kind,0)
        cnf.append([-var(e,c) for e,c in cube])
    with Cadical195(bootstrap_with=cnf) as sat:
        assert not sat.solve()
    print(path.name,len(seen),len(hist),'template / circle witness types; exact edges and numerical UNSAT agreement',flush=True)
if __name__=='__main__':
    directory=Path(sys.argv[1]);model=directory/'w50-models.tsv'
    assert hashlib.sha256(model.read_bytes()).hexdigest()=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e'
    for p in sorted(directory.glob('certified-obstructions-*.json.gz')):verify(p,model)
