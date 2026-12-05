"""Apply forced units and renumber surviving variables for tawSolver 2.6.6."""
from pathlib import Path
import json

root=Path(__file__).resolve().parent
def simplify(src,dst,units=()):
    ls=src.read_text().splitlines()
    original=[tuple(map(int,r.split()[:-1])) for r in ls[1:] if not r.startswith('c')]
    clauses=original + [(u,) for u in units]
    vals={}
    while True:
        us={c[0] for c in clauses if len(c)==1}
        assert not any(-x in us for x in us)
        if not us: break
        for x in us: vals[abs(x)]=x>0
        clauses=[tuple(x for x in c if -x not in us) for c in clauses if not any(x in us for x in c)]
        assert all(clauses)
    used=sorted({abs(x) for c in clauses for x in c})
    f={a:i+1 for i,a in enumerate(used)}
    mapped=[tuple((1 if x>0 else -1)*f[abs(x)] for x in c) for c in clauses]
    dst.write_text(f'p cnf {len(used)} {len(mapped)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in mapped))
    return {'initial':len(original),'forced':vals,'surviving_clauses':len(clauses),'surviving_variables':len(used),'new_variable_to_old':used}
if __name__=='__main__':
    print(json.dumps(simplify(root.parent/'certificate/h4.cnf',root/'h4-units.cnf'),indent=2))
