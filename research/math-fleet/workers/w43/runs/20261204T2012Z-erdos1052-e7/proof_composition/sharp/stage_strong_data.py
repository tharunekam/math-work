#!/usr/bin/env python3
"""Stage exact Strong checker computations without touching mathematical roots."""
from __future__ import annotations
from datetime import datetime, timezone
import hashlib,json,re
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    root=Path(__file__).resolve().parent
    run=root.parents[1]
    out=root/'strong_staging'; out.mkdir(exist_ok=True)
    snap=out/'source_snapshots';snap.mkdir(exist_ok=True)
    inventory={'SevenHighStrong':['threeCapacity','classNumerator','classDenominator','sharpOk','sharpCheck'],
               'SevenFixedStrong':['classNumerator','classDenominator','sharpOk','sharpCheck']}
    plans=[]
    for module,names in inventory.items():
        source=run/'optimized'/(module+'.lean');raw=source.read_bytes()
        snapshot=snap/source.name
        if snapshot.exists() and snapshot.read_bytes()!=raw:
            raise ValueError('An earlier source snapshot must not be overwritten: '+module)
        snapshot.write_bytes(raw)
        lines=raw.decode().splitlines(keepends=True);bodies=[]
        for i,line in enumerate(lines):
            m=re.match(r'^def (\w+)\b',line)
            if m and m[1] in names:
                end=i+1
                while end<len(lines) and (not lines[end].strip() or lines[end][0].isspace()):end+=1
                bodies.append((m[1],''.join(lines[i:end]).rstrip()+'\n'))
        if [name for name,_ in bodies]!=names:raise ValueError('Strong computational declaration inventory changed')
        base=module.removesuffix('Strong')
        content=f'''import {base}Data

/-! Exact computational staging of {module}, observed source SHA-256
{sha(source)}. Mathematical source remains untouched;
this module contains no Strong soundness claim. Adaptation provenance follows
{base} and @nocluetoday's open-math-agents PR #52334. -/

set_option autoImplicit false
local notation "ℕ" => Nat
open {base}
namespace {module}

'''+ '\n'.join(body for _,body in bodies)+f'\nend {module}\n\n#print axioms {module}.sharpCheck\n'
        target=out/(module+'Data.lean');target.write_text(content)
        plans.append({'module':module,'source_sha256':sha(source),'data_source_sha256':sha(target),
                      'source_snapshot':str(snapshot.relative_to(root)),
                      'declarations':[{'name':name,'body_sha256':hashlib.sha256(body.encode()).hexdigest()} for name,body in bodies]})
    original=json.loads((root/'pilot_generated/packing.json').read_text())
    source=['import SevenHighStrongData','import SharpPackedChild0','import SharpPackedChild1','import SharpPackedRoot','',
            '/-! Recheck the identical source-derived packed fixture with staged Strong arithmetic. -/',
            'set_option autoImplicit false','set_option maxRecDepth 4096','set_option maxHeartbeats 4000000','',
            'namespace SevenHighStrongPackingPilot','']
    for part in original['parts']:
        label=part['module'].removeprefix('SharpPacked');X=str(part['X']);N=part['N']
        holes='['+', '.join('('+str(h['X'])+', '+str(h['N'])+')' for h in part['holes'])+']'
        source.extend([f'theorem {label.lower()}_checked : SevenHighStrong.sharpCheck {holes} 64 {X} {N}',
                       f'    SevenHigh.PackingPilot.{label}.certificate = true := by decide +kernel',
                       f'#print axioms {label.lower()}_checked',''])
    source+=['end SevenHighStrongPackingPilot','']
    (out/'SevenHighStrongPackingPilot.lean').write_text('\n'.join(source))
    manifest={'status':'STAGED_UNVERIFIED','created_utc':datetime.now(timezone.utc).isoformat(),
              'script_sha256':sha(Path(__file__)),'plans':plans,'mathematical_roots_modified':False,
              'fixture_sha256':original['fixture_sha256'],'fixture_nodes':original['node_count'],
              'packing_manifest_sha256':sha(root/'pilot_generated/packing.json'),
              'pilot_sha256':sha(out/'SevenHighStrongPackingPilot.lean'),
              'strong_soundness_proved':False,'exact_catalog_target_proved':False}
    (out/'staging.manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':manifest['status'],'declarations':sum(len(p['declarations']) for p in plans),'data_files':[p['module']+'Data.lean' for p in plans]},indent=2))


if __name__=='__main__':main()
