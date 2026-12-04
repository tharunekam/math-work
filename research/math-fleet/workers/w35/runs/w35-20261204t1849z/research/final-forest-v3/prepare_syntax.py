"""Put documentation immediately on its theorem inside existing local option scopes."""
from pathlib import Path
from hashlib import sha256
import json, re
D=Path(__file__).resolve().parent
W=D.parent;V=W/'final-forest-v2'
M=json.loads((V/'assembly.json').read_text())
full=(V/M['submission_path']).read_bytes();assert sha256(full).hexdigest()==M['sha256']
i=full.index(b'\n\n')+2
rx=re.compile(r'(?m)^(?P<doc>/--(?:(?!-/)[\s\S])*?-/[ \t]*\n)(?P<opts>(?:set_option (?:maxRecDepth|maxHeartbeats) \d+ in\n)+)(?P<kind>theorem (?P<name>[\w.]+))')
targets={'root-7321/SquarefreeGapCases.lean':('SquarefreeGapCasesV3.lean',['Closed.mem','Closed.parent_unique','succ_eq']),'Chain9473.lean':('Chain9473V3.lean',['w35_k_q9473'])}
fixes=[]
for row in M['inputs']:
    chunk=full[i:i+row['body_bytes']];i+=row['body_bytes']+1
    assert sha256(chunk).hexdigest()==row['body_sha256']
    found=list(rx.finditer(chunk.decode()))
    if row['path'] not in targets:
        assert not found;continue
    filename,names=targets[row['path']]
    assert [h['name'] for h in found]==names
    fixed=rx.sub(lambda h:h['opts']+h['doc']+h['kind'],chunk.decode())
    assert not rx.search(fixed)
    payload='import '+row['import']+'\n\n'+fixed
    (D/'parts'/filename).write_text(payload)
    for m in found: fixes.append({'name':m['name'],'old_doc':m['doc'].strip(),'scope':m['opts'].strip().splitlines(),'v3_source':filename})
control=D/'parser-control'
for label in ('before','after'):
    code='import Init\n\nnamespace SyntaxControl\n\n'
    for j,fix in enumerate(fixes):
        doc=fix['old_doc'];opts='\n'.join(fix['scope']);pref=(doc+'\n'+opts if label=='before' else opts+'\n'+doc)
        code+=pref+f'\ntheorem demo{j} : True := True.intro\n\n'
    (control/(label+'.lean')).write_text(code+'end SyntaxControl\n')
(D/'doc-placement.json').write_text(json.dumps({'v2_source':M['sha256'],'changes':fixes},indent=2)+'\n')
print({p.name:sha256(p.read_bytes()).hexdigest() for p in (D/'parts').glob('*.lean')})
