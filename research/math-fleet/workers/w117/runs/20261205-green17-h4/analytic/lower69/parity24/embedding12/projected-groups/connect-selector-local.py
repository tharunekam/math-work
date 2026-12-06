"""Use local arithmetic witnesses for the original rows of a generated Green17 selector proof."""
from pathlib import Path
import json, sys
batch = int(sys.argv[1])
prefix = f'Green17Selected{batch}Direct'
ns = f'Green17Projected.Batch{batch}'
with Path('input.cnf').open() as f:
    f.readline()
    rows = [None] + [tuple(map(int, line.split()))[:-1] for line in f]
owners = json.loads(Path('initial-map.json').read_text())
groups = {}
for cid, (field, index) in owners.items():
    groups.setdefault(index, []).append(int(cid))
for index, ids in sorted(groups.items()):
    input_group = f'Input{index:03}'
    name = prefix + f'Source{index:03}'
    lines = [f'import SelectSet{batch}', 'import SelectorLocalRows', 'import ' + prefix + input_group,
        'namespace ' + prefix + '.DirectFacts', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0',
        f'theorem fromSource{index} (v : Nat → Bool) (model : (Green17Projected.source {ns}.cubes).eval v=true) : {input_group} v := by',
        '  constructor']
    for cid in sorted(ids):
        row = rows[cid]
        if len(row) in (3,17) and max(map(abs,row))<=278:
            step = abs(row[1])-abs(row[0])
            m,pol = (2,'false') if len(row)==3 else (16,'true')
            assert step>0 and all(abs(l)==abs(row[0])+j*step and (l>0)==(pol=='true') for j,l in enumerate(row))
            kind = 'Or.inl' if m==2 else 'Or.inr'
            lines.append(f'  · exact Green17Projected.Direct.geometric {ns}.cubes v model {m} {pol} {step-1} {abs(row[0])-1} ({kind} ⟨rfl,rfl⟩) (by decide) (by decide)')
        elif row[0]<-278 and len(row)==2:
            i = -row[0]-279
            z = -((abs(row[1])+1)//2) if row[1]>0 else (abs(row[1])+1)//2
            assert abs(row[1])%2==1
            lines.append(f'  · exact Green17Projected.Direct.implication {ns}.cubes v model {i} ({z}) (by decide) (by decide)')
        else:
            assert row==tuple(range(279,279+len(row)))
            lines.append(f'  · exact Green17Projected.Direct.selector {ns}.cubes v model')
    lines.append('end ' + prefix + '.DirectFacts')
    Path(name+'.lean').write_text('\n'.join(lines)+'\n')
