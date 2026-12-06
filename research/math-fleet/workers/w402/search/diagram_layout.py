"""Keep the distance reductions mathematical and compile each finite search in its proof file."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

worker, prior, dest, staging = (Path(arg).resolve() for arg in sys.argv[1:])
original = json.loads((worker / 'checker/corrected-graph-candidates.json').read_bytes())
layout = json.loads((worker / 'checker/diagram-layout.json').read_bytes())
files = {}
for row in original['files']:
    raw = (prior / row['path']).read_bytes()
    if hashlib.sha256(raw).hexdigest() != row['sha256']:
        raise ValueError('unexpected original graph certificate: ' + row['path'])
    files[row['path']] = raw.decode('utf8')

pattern=re.compile(r'^namespace (\S+)\s*\n(.*?)^end \1 *$',re.M|re.S)
for d in range(2,6):
    records=[r for r in original['files'] if r['distance']==d]
    first=min((r for r in records if r['kind']=='reduction'),key=lambda r:len(r['path']))['path']
    text=files[first];imports,body=text.split('\n\n',1);helpers,main=body.split('namespace OMA.R_',1)
    near=[]
    if d<=4:
        for _,key in [(0,'theorem exists_tight_spanning '),(1,'private def nearEither '),(2,'theorem original_short_case ')]:
            block,= [m.group() for m in pattern.finditer(helpers) if key in m.group(2)]
            helpers=helpers.replace(block+'\n\n','',1)
            if key.startswith('private def'):
                old='private def nearEither {V : Type*} (G : SimpleGraph V) (a b x : V) : Prop :=\n  x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x\n\n'
                assert block.count(old)==1 and block.count('nearEither G a b x')==1
                block=block.replace(old,'').replace('nearEither G a b x','(x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x)')
            if key=='theorem original_short_case ':
                for graph in ['K','G']:
                    assert block.count('Dyadic '+graph)==1
                    block=block.replace('Dyadic '+graph,'(∃ e : ℕ, 2 ≤ e ∧ cycleGraph (2^e) ⊑ '+graph+')')
                for label in ('a', 'b'):
                    old = f'      · exact (congrArg G.degree h{label}).trans (le_antisymm at{label.upper()} (floor {label}))'
                    new = f'      · rw [h{label}]\n        exact Nat.le_antisymm at{label.upper()} (floor {label})'
                    if block.count(old) != 1:
                        raise ValueError('unexpected marked degree endpoint: ' + label)
                    block = block.replace(old, new)
            near.append(block)
    registeredImport,extraImports=imports.split('\n',1)
    if d<=4:
        obsolete='theorem direct_matrix_growth_search_conclude '
        assert helpers.count(obsolete)==1
        begin=helpers.index(obsolete);end=helpers.index('\nend ',begin)
        name=obsolete.split()[1]
        assert sum(files[r['path']].count(name) for r in records)==1
        helpers=helpers[:begin]+helpers[end+1:]
    files[first]=(imports if d<=4 else registeredImport)+'\n\n'+'\n\n'.join(near)+('\n\n' if near else '')+'namespace OMA.R_'+main
    for r in records:
        if r['kind']!='proof':continue
        path=r['path'];line,remaining=files[path].split('\n',1)
        files[path]=line+'\n'+(extraImports+'\n' if d>4 else '')+helpers+remaining

# Keep the separately enrolled distance-six split byte-identical.
d6 = staging / 'distance-six'
subprocess.run([sys.executable, str(worker/'search/build_shell_diagram_six.py'), str(worker), str(d6)], check=True)
for row in original['files']:
    if row['distance'] == 6:
        files[row['path']] = (d6 / 'shell-diagram' / row['path']).read_text('utf8')

for row in original['files']:
    name = row['path']
    raw = files[name].encode('utf8')
    expected = layout['files'][name]
    if len(raw) != expected['bytes'] or len(raw) > 524288 or hashlib.sha256(raw).hexdigest() != expected['sha256']:
        raise ValueError('final diagram source or length differs: ' + name)
    target = dest / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    row.update(expected)

staged = staging / 'evidence'
(staged / 'checker').mkdir(parents=True)
official = original['official_staging']
official['head'] = layout['canonical']
(staged / 'checker/corrected-graph-candidates.json').write_text(json.dumps(original))
(staged / 'checker/short-geometric-package.json').symlink_to(worker / 'checker/short-geometric-package.json')
for row in original['original_verified_six']:
    target = staged / row['source']
    target.parent.mkdir(parents=True, exist_ok=True)
    target.symlink_to(worker / row['source'])
print('Reproduced the 41 original diagram alternatives and six unchanged prerequisites.')
