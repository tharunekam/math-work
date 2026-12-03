from pathlib import Path
import hashlib, json
root = Path(__file__).resolve().parent
forward, reflected = set(), set()
per_scale = []
for h in range(1, 6):
    f, g = set(), set()
    for a in range(278 - 48*h):
        f.add(tuple(sorted(-(a+q*h+1) for q in [17,20,22,29,31,34])))
        g.add(tuple(sorted(-(a+q*h+1) for q in [14,17,19,26,28,31])))
    per_scale.append({'h':h,'forward':len(f),'reflected':len(g),'reflected_only':len(g-f)})
    forward |= f
    reflected |= g
base = root.parent/'certificate/h4.cnf'
strengthened = root.parent/'strategy/motif6.cnf'
def clauses(p):
    return {tuple(sorted(map(int,line.split()[:-1]))) for line in p.read_text().splitlines() if line and line[0] not in 'cp'}
added = clauses(strengthened) - clauses(base)
assert added == forward|reflected
assert len(forward|reflected)==715
result = {'kind':'placement enumeration and exact generated-CNF comparison','forward':len(forward),'reflected':len(reflected),'overlap':len(forward&reflected),'union':len(added),'per_scale':per_scale,'base_sha256':hashlib.sha256(base.read_bytes()).hexdigest(),'six_motif_sha256':hashlib.sha256(strengthened.read_bytes()).hexdigest(),'exact_clause_set_match':True,'full_H4_proved':False}
(root/'placements.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
