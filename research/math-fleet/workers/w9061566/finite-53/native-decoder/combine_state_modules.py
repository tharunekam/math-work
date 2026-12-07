"""Group declarations into moderate modules to reuse loaded Lean dependencies."""
from pathlib import Path
import json,sys
root=Path(sys.argv[1])
bounds=json.loads((root/'boundaries.json').read_bytes())
m=len(bounds)
def content(p):
    return '\n'.join(line for line in p.read_text().splitlines() if not line.startswith('import '))+'\n'
def join(name,imports,paths):
    (root/(name+'.lean')).write_text(''.join('import '+i+'\n' for i in imports)+''.join(content(p) for p in paths))
join('DualAllSnapshots53',['PackedStates53'],[root/f'DualSnapshot{i:02d}.lean' for i in range(m+1)])
join('DualEndpoints53',['DualAllSnapshots53'],[root/'DualInitial53.lean',root/'DualFinalBox53.lean'])
for start in range(0,m,5):
    join(f'DualTransitions{start:02d}',['DualAllSnapshots53'],
         [root/f'DualStep{i:02d}.lean' for i in range(start,min(m,start+5))])
glue=Path(sys.argv[2]).read_text().splitlines()
glue=['import DualEndpoints53']+[f'import DualTransitions{i:02d}' for i in range(0,m,5)]+[l for l in glue if not l.startswith('import ')]
(root/'BoxMin53.lean').write_text('\n'.join(glue)+'\n')
