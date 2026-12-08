import json
from pathlib import Path
import sys
d=json.loads(Path(sys.argv[1]).read_text()); c=d['config']; w=c['w']; dest=Path(sys.argv[2])
ns=f'WitegRow{w}'
def frac(pair): return '⟨'+','.join(map(str,pair))+'⟩'
def ls(nums): return '['+','.join(map(str,nums))+']'
options='set_option maxRecDepth 64000\nset_option maxHeartbeats 20000000\n'
line=f'''module
public import WitegForest
@[expose] public section
{options}
namespace {ns}
open WitegForest
def cfg : Config := ⟨{w},{c['Z']},{str(c['residue']).lower()},{frac(c['base'])},
  {ls(c['terminals'])},{frac(c['tailCap'])},true⟩

theorem config_eq : makeConfig {w} {d['e']} .{'sixHoles' if c['residue'] else 'ordinary'} = cfg := by
  rfl
#print axioms config_eq
'''
for it in d['termCaps']:
    L=it['L']; line+=f'def term{L} : Fraction := {frac(it["value"])}\n'
    line+=f'theorem term{L}_eq : terminalCap cfg {L} = term{L} := by rfl\n'
line+=f'end {ns}\n'
(dest/f'WitegRejectedConfig{w}.lean').write_text(line)
