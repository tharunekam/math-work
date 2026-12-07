"""Verify that a slot has two neighbors in separately admissible neutral rows."""
from fractions import Fraction
from collections import defaultdict
from pathlib import Path
from audit import independent_front
from port_filter import M
import json,sys,hashlib
def check_forest(edges,targets):
    g=dict(edges); assert len(g)==len(edges)
    inc={y for _,y in edges};assert len(inc)==len(edges)
    used=set()
    for src in g.keys()-inc:
        u=src
        while u in g:
            assert u not in used
            used.add(u);u=g[u]
        if src in targets and isinstance(u,tuple):assert u==targets[src]
    assert used==g.keys()
def main(f):
    data=Path(f).read_bytes();summary=[]
    targets={('s',2):('e',0),('s',4):('e',1),('s',10):('e',10),('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}
    for line in data.splitlines():
        d=json.loads(line);C,shift,sink=d['C'],d['s'],d['z']
        (outgoing,incoming),front=independent_front(C)
        fixed=[(a+shift if a>=0 else ('s',-a),b+shift if b>=0 else ('e',-b)) for a,b in M]+[(sink,('e',0))]
        assert sink%2==shift%2==C%2
        assert all((not isinstance(a,int) or a in outgoing) and (not isinstance(b,int) or b in incoming) for a,b in fixed)
        out=outgoing-{a for a,b in fixed};inc=incoming-{b for a,b in fixed}
        outopt=defaultdict(set);inopt=defaultdict(set);n=0
        for row in d['rows']:
            assert len({a+b for a,b in row})==1
            assert sum(Fraction(1,b-a) for a,b in row)==0
            check_forest(list(front.items())+fixed+row,targets)
            for a,b in row:
                assert a in out and b in inc
                outopt[a].add(b);inopt[b].add(a)
            n+=1
        assert all(len(outopt[a])>=2 for a in out) and all(len(inopt[b])>=2 for b in inc)
        summary.append({'C':C,'s':shift,'z':sink,'neutral_rows':n})
    assert [d['C'] for d in summary]==list(range(62,92))
    print(json.dumps({'verdict':'verified locally supported candidate at every width','source_sha256':hashlib.sha256(data).hexdigest(),'count':len(summary),'rows':sum(r['neutral_rows'] for r in summary),'cases':summary}))
if __name__=='__main__':main(sys.argv[1])
