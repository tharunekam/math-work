#!/usr/bin/env python3
"""Rebuild the finite bound candidate from exact input bytes, without invoking Lean."""
from pathlib import Path
import re, hashlib, json, sys
D=Path(__file__).resolve().parent
W=D.parent
PINS=json.loads((D/'inputs.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
target=PINS['target']
module=PINS['import']
short=PINS['base_import']
sections=[]
ledger=[]
def req(v,msg):
    if not v: raise ValueError(msg)
def read(row):
    data=(W/row['path']).read_bytes()
    req(len(data)==row['bytes'] and sha(data)==row['sha256'],'changed source: '+row['path'])
    return data.decode()
req(PINS['inputs'][-1]['role']=='wrapper','wrapper must be last')
for spec in PINS['inputs']:
    source=read(spec)
    role=spec['role']
    changes=[]
    if role=='license':
        body='/-\nApache License accompanying the attributed Lean source portions below.\n'+source.rstrip()+'\n-/'
    else:
        body=source
        imp=spec['import']
        if imp:
            req(body.startswith('import '+imp+'\n'),'unexpected import: '+spec['path'])
            body=body[len('import '+imp+'\n'):]; changes.append('Remove standalone import covered by canonical top-level import.')
        if role=='gap':
            old='License: Creative Commons Attribution 4.0 International,\nhttps://creativecommons.org/licenses/by/4.0/ .'
            new='Licenses per the archive STATEMENT.md: Lean and Python sources Apache-2.0;\nprose CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).\nFull Apache-2.0 text accompanies the adapted Lean source in this file.'
            req(body.count(old)==1,'unexpected license header')
            body=body.replace(old,new);changes.append('Correct source versus prose license per primary STATEMENT.md; mathematical bytes unchanged.')
        if role=='chain':
            # This is the same theorem-local option rewrite as integrate_target.py.
            pattern=r'^set_option (maxRecDepth|maxHeartbeats) ([0-9]+)\s*$'
            opts=re.findall(pattern,body,re.M)
            body=re.sub(pattern,'',body,flags=re.M)
            if opts:
                prefix=''.join(f'set_option {name} {value} in\n' for name,value in opts)
                body=re.sub(r'^(?=(?:theorem|lemma)\s)',lambda _:prefix,body,flags=re.M)
                changes.append('Narrow resource options to each theorem: '+str(opts))
        for cmd in spec['remove_diagnostics']:
            line=cmd+'\n'
            req(body.count(line)==1,'diagnostic not present exactly once: '+cmd)
            body=body.replace(line,'')
            changes.append('Remove standalone diagnostic '+cmd)
    body=body.strip()+'\n'
    sections.append(body)
    ledger.append({**spec,'body_sha256':sha(body.encode()),'body_bytes':len(body.encode()),'changes':changes})
out=('import '+module+'\n\n'+'\n'.join(sections)).encode()
req(len(out)<=524288,'source over upstream size limit')
req(out.count(b'theorem OMA.solution : '+PINS['exact_type'].encode()+b' := by')==1,'incorrect solution type')
req(len(re.findall(rb'(?m)^import ',out))==1,'extra import')
req(not re.search(rb'(?m)^#(?:print|eval|check|reduce)\b',out),'diagnostic remains')
path=D/'proofs'/(target+'.lean')
path.parent.mkdir(exist_ok=True)
path.write_bytes(out)
manifest={'schema':1,'scope':'exact step source candidate; static assembly only','target':target,'submission_path':'proofs/'+path.name,
          'statement':PINS['exact_type'],'checker':PINS['checker'],'formal_conjectures':PINS['formal_conjectures'],'lean':PINS['lean'],
          'witness_bound':15682,'forest_cases':[7321,7841],'balance_cases':[7873,8513,8761,9433,9473,9833],
          'direct_cases':[7561,7817,9497],'bytes':len(out),'sha256':sha(out),'official_checked':False,'target_complete':False,
          'inputs':ledger}
(D/'assembly.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({k:manifest[k] for k in ('submission_path','bytes','sha256','official_checked')}))
