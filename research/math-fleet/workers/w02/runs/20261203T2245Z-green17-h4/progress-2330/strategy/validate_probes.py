from pathlib import Path
import json,hashlib
p=Path(__file__).resolve().parent
data=(p.parent/'certificate'/'h4.cnf').read_text().splitlines()
db={i:tuple(map(int,line.split()[:-1])) for i,line in enumerate(data[1:],1)}
def run(pre):
    added=[]; hints_total=0; inputset=set(map(frozenset,db.values())); seen=set()
    for line in (p/(pre+'-rup.lrat')).read_text().splitlines():
        words=list(map(int,line.split())); z=words.index(0)
        assert words[-1]==0 and words[0]==len(db)+1+len(added)
        c=words[1:z]; hints=words[z+1:-1]; falses=set(c); assert len(falses)==len(c)
        for j,ref in enumerate(hints):
            remain=[x for x in db[ref] if x not in falses]
            if j==len(hints)-1:assert not remain
            else:
                assert len(remain)==1 and remain[0] not in falses and -remain[0] not in falses
                falses.add(-remain[0])
        assert hints
        hints_total+=len(hints);f=frozenset(c);assert f not in seen
        seen.add(f);added.append(c)
    new=[c for c in added if frozenset(c) not in inputset]
    body=[data[0].replace(str(len(db)),str(len(db)+len(new)))]+data[1:]+[' '.join(map(str,c))+' 0' for c in new]
    content=('\n'.join(body)+'\n').encode()
    (p/(pre+'-complete.cnf')).write_bytes(content)
    return {'from_original_input_only':len(added),'original_formula_duplicates':len(added)-len(new),'new_original_RUP_clauses':len(new),'hints':hints_total,'strengthened_sha256':hashlib.sha256(content).hexdigest()}
report={name:run(name) for name in ('plain','guarded')}
(p/'validated-strengthening.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
