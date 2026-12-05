"""Measure how much of each learned clause is recoverable by linear resolution."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import gzip,json

def reconstruct(cnf, lrat):
    db=[None]
    for l in cnf.read_text().splitlines():
        if l and not l.startswith(('c','p')):
            db.append(frozenset(map(int,l.split()[:-1])))
    original_n=len(db)-1
    db={i:c for i,c in enumerate(db) if i}
    hist=Counter();extra_hist=Counter();occ=0;extra=0;skips=0
    for line in gzip.open(lrat,'rt'):
        z=list(map(int,line.split()));i=z.index(0,1);ident=z[0];cl=frozenset(z[1:i]);h=z[i+1:-1]
        assert h
        result=set(db[h[-1]])
        for j in reversed(h[:-1]):
            predecessor=db[j]
            pivots={x for x in predecessor if -x in result}
            if not pivots:
                skips+=1
                continue
            assert len(pivots)==1,(ident,j,pivots)
            p=pivots.pop();result.remove(-p);result.update(predecessor-{p})
        if not result.issubset(cl):
            raise AssertionError((ident,result-cl))
        ex=cl-result;assert not ex or len(result)<=len(cl)
        hist[len(cl)] += 1;extra_hist[len(ex)]+=1;extra+=len(ex);occ+=len(cl)
        db[ident]=cl
    return {"original_cnf_inputs":original_n,"learned":sum(hist.values()),"original_learned_literals":occ,"weakening_literals":extra,"exactly_reconstructed":extra_hist[0],"excluded_nondependencies":skips,"extra_histogram":dict(sorted(extra_hist.items()))}

if __name__=='__main__':
    p=ArgumentParser();p.add_argument("cnf",type=Path);p.add_argument("proof",type=Path);a=p.parse_args()
    print(json.dumps(reconstruct(a.cnf,a.proof),indent=2))
