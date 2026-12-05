"""Finish the measurable four-case package with the exact registered leaf statements."""
import sys
import hashlib
import json
from pathlib import Path
from shutil import copyfile
base=Path('w138-split')
refined='--refined' in sys.argv[1:]
local=Path('w138-bridge-audit/refinements/ft' if refined else 'w138-bridge-audit/fallback/measured')
plan=json.loads((local/'manifest.json').read_text())
dest=base/'package'
(dest/'proofs').mkdir(parents=True,exist_ok=True)
(dest/'reductions').mkdir(exist_ok=True)
copyfile(local/plan['reduction'],dest/plan['reduction'])
new_module='OMAReductions.R_'+Path(plan['reduction']).stem.replace('.','_')
out=[]
for i,leaf in enumerate(plan['leaves']):
    tag=(('2340+abc1+cde0','2340+abc1+cde1') if refined else ('2340+abc0','2340+abc1','2341+abc0','2341+abc1'))[i]
    folder=base/tag
    core=(folder/'Finite.lean').read_text()
    assert core.startswith('import OMAReductions.')
    core='import '+new_module+'\n'+core.split('\n',1)[1]
    lhs=leaf['hypothesis']
    body=(local/'bridges'/f'{lhs}.lean').read_text()
    names=[f'h{j}' for j in range(7+len(leaf['pins']))]
    cls=leaf['type']
    tail = (f'\ntheorem OMA.solution : {cls} := by\n'
        '  apply W138LeafBridge.semanticToLeaf\n  intro h hp '+' '.join(names)+'\n'
        '  apply W93Geom.finiteOutcome h hp\n  intro u hu\n'
        '  simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu\n'
        '  rcases hu with '+' | '.join(['rfl']*len(names))+' <;>\n'
        '    first | '+' | '.join('exact '+n for n in names)+'\n')
    file='proofs/'+Path(plan['reduction']).stem+'.'+lhs+'.lean'
    data=(core+'\n'+body+tail).encode()
    (dest/file).write_bytes(data)
    out.append({'file':file,'target':cls,'pins':leaf['pins'],'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest(),'within_file_limit':len(data)<=524288})
(dest/('FT-MANIFEST.json' if refined else 'MANIFEST.json')).write_text(json.dumps(out,indent=2)+'\n')
print([(r['file'].split('.')[-2],r['bytes']) for r in out])
