"""Independent RUP audit for the incomplete 1000-conflict LRAT trace."""
from pathlib import Path
import json
from collections import Counter
ROOT=Path(__file__).resolve().parent
cl={idx:tuple(map(int,line.split()[:-1])) for idx,line in enumerate((ROOT/'h4.cnf').read_text().splitlines()[1:],1)}
counts=Counter()
max_id=max(cl)
for line in (ROOT/'sample.lrat').read_text().splitlines():
    head,*xs=line.split()
    if xs[0]=='d':
        assert xs[-1]=='0'
        for r in xs[1:-1]:
            del cl[int(r)]
        counts['deletion_lines']+=1
        counts['deleted_clauses']+=len(xs)-2
        continue
    cid=int(head)
    assert cid>max_id
    max_id=cid
    xs=list(map(int,xs))
    sep=xs.index(0)
    lits=tuple(xs[:sep])
    hints=xs[sep+1:-1]
    assert xs[-1]==0 and hints and min(hints)>0
    vals={abs(l):l<0 for l in lits}
    assert len(vals)==len(lits)
    conflict=False
    for r in hints:
        assert not conflict
        unresolved=[]
        for l in cl[r]:
            v=vals.get(abs(l))
            if v is None:
                unresolved.append(l)
            else:
                assert v!=(l>0), (cid,r,'satisfied reason')
        if not unresolved:
            conflict=True
        else:
            assert len(unresolved)==1,(cid,r,unresolved)
            l=unresolved[0]
            vals[abs(l)]=(l>0)
    assert conflict
    counts['verified_RUP_additions']+=1
    counts['checked_nonnegative_hints']+=len(hints)
    counts['derived_empty_clause']+=not bool(lits)
    cl[cid]=lits
print(json.dumps(counts,indent=2))
