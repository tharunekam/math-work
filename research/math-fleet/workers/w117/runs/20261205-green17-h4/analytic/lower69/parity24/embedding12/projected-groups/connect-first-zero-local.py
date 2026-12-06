"""Name every initial source clause of the 139-site sparse problem by its arithmetic coordinates."""
from pathlib import Path
import sys,json
second = int(sys.argv[1])
prefix = f'Green17Corner{second}Direct'
namespace = f'Green17FirstZero.FirstZeroWS{second}'
gate = lambda i,k: 1950 if k==0 else 1951 if i==0 else 140+(i-1)*13+k-1
rows = [None]
tags = [None]
def add(tag, clause):
    source = tuple(dict.fromkeys(clause))
    if any(-l in source for l in source):
        return
    rows.append(source)
    tags.append(tag)
for m in [2,16]:
    for d in range(1,(138//m)+1):
        for a in range(139-m*d):
            add(f'.geometry {m} {str(m==16).lower()} {d-1} {a}',[(1 if m==16 else -1)*(a+j*d+1) for j in range(m+1)])
for i in range(1,140):
    for k in range(1,14):
        o,b,q = gate(i-1,k),gate(i-1,k-1),gate(i,k)
        for t,c in enumerate([[-o,q],[-i,-b,q],[-q,o,i],[-q,o,b]]):
            add(f'.transition {i-1} {k-1} {t}', c)
for w,b in [(17,1),(34,2),(51,3),(62,4),(73,5),(85,6),(102,8)]:
    for s in range(140-w):
        for k in range(13):
            add(f'.window {s} {w} {k} {b}',[-gate(s,k),gate(s+w,k+b) if k+b<=13 else 1951])
context = [[1950],[-1951],[-gate(139,13)],[1],[-139]]+[[-i-1] for i in range(1,second)]+[[second+1]]
patterns = {16:[0,16,33,38,55,62,71,84,88,93,107,122],17:[0,17,32,46,51,55,68,77,84,101,106,123]}
if second in patterns:
    context.append([-i-1 for i in patterns[second]])
for t,c in enumerate(context):
    add(f'.context {t}',c)
with Path('input.cnf').open() as f:
    header = f.readline().split()
    actual = [None]+[tuple(map(int,line.split()))[:-1] for line in f]
assert actual==rows and len(actual)==int(header[3])+1
def literal_row(xs):
    return '['+','.join('('+str(abs(l)-1)+','+str(l>0).lower()+')' for l in xs)+']'
owners = json.loads(Path('initial-map.json').read_text())
groups = {}
for cid, (field, index) in owners.items():
    groups.setdefault(index,[]).append(int(cid))
for index,ids in sorted(groups.items()):
    input_group = f'Input{index:03}'
    name = prefix+f'Source{index:03}'
    lines = [f'import '+prefix+input_group,'import FirstZeroLocalRows','namespace '+prefix+'.DirectFacts',
        'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
        f'theorem fromSource{index} (v : Nat → Bool) (model : (Green17FirstZero.source {second} true).eval v=true) : {input_group} v := by',
        '  constructor']
    for cid in sorted(ids):
        lines.append(f'  · exact Green17FirstZero.LocalReason.reason {second} ({tags[cid]}) (by decide) {literal_row(rows[cid])} (by decide) (by decide) v model')
    lines.append('end '+prefix+'.DirectFacts')
    Path(name+'.lean').write_text('\n'.join(lines)+'\n')
print(f'{len(actual)-1} arithmetic rows agree exactly, {len(owners)} distinct local witnesses.',flush=True)
