"""Emit an axiom audit for each public theorem in the local module closure."""
import re
from pathlib import Path
out=Path(__file__).parent
modules=(out/'modules.txt').read_text().splitlines()
theorems=[]
for m in modules:
    if m!='Axioms':
        theorems+=re.findall(r'^theorem ([^\s(:]+)',(out/(m+'.lean')).read_text(),re.MULTILINE)
assert len(set(theorems))==len(theorems)
(out/'Axioms.lean').write_text('import Necessary\nimport TypeAudit\nnamespace W01MO364725.TwoComponent\n' +
    ''.join(f'#print axioms {x}\n' for x in theorems) + 'end W01MO364725.TwoComponent\n')
print(len(theorems), 'public theorems')
