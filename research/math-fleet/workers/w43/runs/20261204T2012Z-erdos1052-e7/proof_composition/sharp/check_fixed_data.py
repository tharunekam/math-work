#!/usr/bin/env python3
"""Check the exact fixed-five packed fixture against both light checkers."""
from datetime import datetime,timezone
import hashlib,importlib.util,json,os,re,subprocess,sys
from pathlib import Path
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
out=root/'strong_staging'
workspace=Path('/workspace/scratch/0cb2449a39b6')
build=workspace/'audit/seven-strong-data-build';build.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
manifest=json.loads((out/'fixed.packing.manifest.json').read_text())
if sha(out/'SevenFixedStrongPackingPilot.lean')!=manifest['source_sha256'] or sha(out/'SharpFixedPacking.lean')!=manifest['decoder_sha256']:
    raise ValueError('Fixed source or decoder changed')
if sha(root/'generate_pilot.py')!=manifest['shared_codec_sha256'] or sha(root/'pack_fixed_pilot.py')!=manifest['generator_sha256']:
    raise ValueError('Fixed packing code changed')
previous=json.loads((out/'data.receipt.json').read_text())
if previous['status']!='PASS':raise ValueError('Strong computational dependencies have not passed')
for row in previous['commands']:
    if sha(Path(row['command'][-1]))!=row['source_sha256'] or sha(build/(row['module']+'.olean'))!=row['olean_sha256']:
        raise ValueError('Strong computational dependency changed')
spec=importlib.util.spec_from_file_location('resource_runner',root/'check_pilot.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
env=dict(os.environ)
env['LEAN_PATH']=':'.join(map(str,[build,workspace/'audit/seven-data-split-build',workspace/'audit/seven-sharp-build',workspace/'audit/fermat-composite-build']))+':'+env.get('LEAN_PATH','')
modules=['SharpFixedPacking','SevenFixedStrongPackingPilot'];rows=[]
for module in modules:
    row=m.compile_one(out/(module+'.lean'),build,env,2048,50);rows.append(row)
    print(json.dumps({k:row[k] for k in ['module','exit_status','elapsed_seconds','peak_rss_kib','stdout','stderr']}),flush=True)
    if row['exit_status'] or row['forbidden_tokens_outside_comments'] or not row['source_unchanged_during_compile']:break
text='\n'.join(row['stdout'] for row in rows)
reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
free=re.findall(r"'([^']+)' does not depend on any axioms",text)
unknown=sorted({a.strip() for _,deps in reports for a in deps.split(',') if a.strip() not in {'propext','Classical.choice','Quot.sound'}})
expected={'SevenFixedStrongPackingPilot.'+x for x in ['consumed','base_checked','strong_checked']}
passed=len(rows)==len(modules) and all(row['exit_status']==0 and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] for row in rows) and not unknown and ({n for n,_ in reports}|set(free))==expected
receipt={'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),
         'commands':rows,'axiom_reports':reports,'axiom_free_reports':free,'unapproved_axioms':unknown,
         'resource_caps':{'lean_threads':1,'lean_memory_limit_mib':2048,'per_module_wall_timeout_seconds':50},
         'lean_version':subprocess.check_output(['lean','--version'],text=True,env=env).strip(),
         'packing_manifest_sha256':sha(out/'fixed.packing.manifest.json'),'driver_sha256':sha(Path(__file__)),
         'strong_data_receipt_sha256':sha(out/'data.receipt.json'),
         'fixture_sha256':manifest['fixture_sha256'],'fixture_nodes':manifest['fixture_nodes'],
         'strong_soundness_proved':False,'exact_catalog_target_proved':False,
         'scope':'Original and Strong checkers accept one 15-node fixed-five source-derived packed subtree; no Strong mathematical soundness claimed.'}
(out/'fixed.data.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
raise SystemExit(0 if passed else 1)
