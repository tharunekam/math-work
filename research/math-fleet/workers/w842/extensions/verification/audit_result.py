"""Check all module hashes and parse the fresh exact-type axiom audit."""
from pathlib import Path
import hashlib
import json
import re

out=Path('result')
req=json.loads((out/'input.json').read_bytes())
state=json.loads((out/'module-results.json').read_bytes())
assert set(state)=={q['name'] for q in req['modules']}
for q in req['modules']:
    name=q['name']
    assert state[name]['status']=='passed' and state[name]['exit']==0
    assert hashlib.sha256((out/'sources'/(name+'.lean')).read_bytes()).hexdigest()==state[name]['source_sha256']==q['sha256']
    for line in (out/'modules'/(name+'.jsonl')).read_text().splitlines():
        if line.strip():
            msg=json.loads(line)
            assert msg.get('severity') not in ('warning','error'),msg
audit=(out/'fresh-audit.txt').read_text()
name='EricksonFamily.avoid_extension_targets'
match=re.fullmatch("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]\s*",audit)
assert match,audit
axioms={a.strip() for a in match.group(1).split(',') if a.strip()}
assert axioms<={'propext','Classical.choice','Quot.sound'}
(out/'verdict.json').write_text(json.dumps({'accepted':True,'theorem':name,'total_modules':len(state),
    'scope':'private all-c theorem for 21 target values outside the 432-palette XOR construction','axioms':sorted(axioms),'fresh_type_check':True},indent=2)+'\n')
