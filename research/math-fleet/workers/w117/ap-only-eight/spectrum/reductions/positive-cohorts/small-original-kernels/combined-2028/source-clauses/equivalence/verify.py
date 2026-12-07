"""Verify both positive-hint RUP derivations over the exact original signed geometry."""
from pathlib import Path
import hashlib, json, sys
root=Path(__file__).resolve().parent
raw=Path(sys.argv[1]).read_bytes()
receipt=json.loads((root/'equivalence.json').read_text())
def digest(x): return hashlib.sha256(x).hexdigest()
assert digest(raw)==receipt['original_sha256']
original=[list(map(int,l.split()[:-1])) for l in raw.decode().splitlines() if l and l[0] not in 'pc']
assert len(original)==21602
def rows(p): return [list(map(int,l.split()[:-1])) for l in p.read_text().splitlines()]
old=rows(root.parent/'recovered141.cnf')
new=rows(root/'short126.cnf')
assert len(old)==141 and sum(map(len,old))==2284
assert len(new)==126 and sum(map(len,new))==1572
def check(seed,targets,label):
    db=original.copy()+seed
    proof=(root/(label+'.lrat')).read_bytes()
    r=receipt[label]
    assert digest(proof)==r['proof_sha256']
    for line in proof.decode().splitlines():
        tokens=list(map(int,line.split()))
        stop=tokens.index(0)
        identity,clause,hints=tokens[0],tokens[1:stop],tokens[stop+1:-1]
        assert identity==len(db)+1 and tokens[-1]==0 and hints
        fixed={-l for l in clause}
        for j,i in enumerate(hints):
            source=db[i-1]
            assert not any(l in fixed for l in source)
            live=[l for l in source if -l not in fixed]
            if j+1==len(hints): assert not live
            else: assert len(live)==1; fixed.add(live[0])
        db.append(clause)
    for target,i in zip(targets,r['ids'],strict=True): assert set(target)==set(db[i-1])
    print(label,{'source_count':len(seed),'proved_targets':len(targets),'checked_steps':r['steps'],'positive_hints':r['hints']})
check(old,new,'forward')
check(new,old,'reverse')
