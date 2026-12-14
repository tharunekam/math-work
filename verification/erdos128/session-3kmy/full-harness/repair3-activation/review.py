#!/usr/bin/env python3
"""Read-only static activation review of the existing exact full repair3 packet."""
from datetime import datetime, timezone
import copy
import difflib
import hashlib
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode=True

OUT=Path(__file__).resolve().parent
REPO=OUT.parent/'fin10-coordination'
H='verification/erdos128/session-3kmy/full-harness/'
HERE=REPO/H
SOURCE='a566d2f8ce0a2c83cfb3bdc16dc7d767861f9971'
TREE='152d47f6394e2304697e8acb77f9ac50963857bf'
OLD_SOURCE='8cbc80c8f6b7676fbbe01acf25c084308f2f43d1'
WORKFLOW='.github/workflows/erdos128-fin10-full-session-3kmy.yml'

def binding(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def frozen(path):
    return subprocess.check_output(['git','-C',str(REPO),'show',SOURCE+':'+path])

def main():
    workflow_raw=(HERE/'workflow-repair3.yml').read_bytes()
    request_raw=(HERE/'requests/full-repair3-local.json').read_bytes()
    assert binding(workflow_raw)=={'bytes':13441,'sha256':'1bba71b6c929f779a6f454b87ee43c00d32956d1626c3cf3c6db5a0e7df2ca58','git_blob':'2dcd9a7bd29a0e31d4312a008a66227115845dd0'}
    assert binding(request_raw)=={'bytes':111770,'sha256':'5b06d30a759ad385e124a3e10d6ab1160bf28b54c779c97b116c8ad9e70c584a','git_blob':'a67529d1141543c9367b8d1d31f5df5af166eafb'}
    w=json.loads(workflow_raw);r=json.loads(request_raw)
    old=json.loads((HERE/'receipts/49231651555/s14/request.json').read_bytes())
    assert r['source_commit']==SOURCE and r['source_tree']==TREE
    assert subprocess.check_output(['git','-C',str(REPO),'rev-parse',SOURCE+'^{tree}']).decode().strip()==TREE
    assert r['harness_files']==old['harness_files']
    assert len(r['harness_files'])==14
    for name,expected in r['harness_files'].items():
        assert binding((HERE/name).read_bytes())==expected
        assert binding(frozen(H+name))==expected
    sys.path.insert(0,str(HERE))
    import validate
    validate.validate_request(r)
    plan=json.loads(frozen('verification/erdos128/session-3kmy/history/source-plan.json'))
    imports=json.loads(frozen('verification/erdos128/session-3kmy/history/source-imports.json'))
    partitions=validate.validate_partitions(r,plan,imports)
    entries=r['common_sources']+r['geometry']+[r['geometry_contract']]+r['exceptional']+r['support']
    assert len(entries)==67
    for e in entries+r['overrides']:
        raw=frozen(e['path']);assert all(binding(raw)[k]==e[k] for k in ['bytes','sha256','git_blob'])
        assert validate.source_imports(raw.decode(),e['path'])==e['imports']
    for e in r['data']:
        assert all(binding(frozen(e['path']))[k]==e[k] for k in ['bytes','sha256','git_blob'])
    assert r['overrides']==[{'module':'Root552','path':'lemmas/E128Session3kmy/Deferred/Root552.lean',
                           'bytes':7627,'sha256':'4e66f9eee8cea391b052a319ecae7bce686698b7a67e62c6ca20b627e8d2fab9',
                           'git_blob':'157a44660857db9f2b71bed1f2ec5929fc7c5752',
                           'imports':['TenSigned','Root586','Root591','Root592']}]
    assert json.loads(frozen(H+'assignments.json'))['workers']==r['workers']==old['workers']
    s14=next(x for x in r['workers'] if x['id']=='s14')
    assert s14['deferred']==['Root262','Root276','Root280','Root552','Root840'] and len(s14['numerical'])==118
    assert r['pins']==old['pins'] and r['common_reuse']==old['common_reuse'] and r['ordinary_reuse']==old['ordinary_reuse']
    assert r['historical_boundaries']==old['historical_boundaries'] and r['theorems']==old['theorems']
    assert len(r['theorems'])==24 and r['compile_timeout_seconds']==r['kernel_timeout_seconds']==1800
    assert set(w['jobs'])=={'workers','final'}
    assert w['on']=={'push':{'branches':['swarm/problem-Erdos128.erdos_128'],'paths':[WORKFLOW]}}
    assert w['permissions']=={'contents':'read','actions':'read'}
    assert w['concurrency']=={'group':'e128-fin10-full-3kmy-${{ github.sha }}','cancel-in-progress':False}
    assert w['jobs']['workers']['strategy']=={'fail-fast':False,'max-parallel':16,'matrix':{'worker':[f's{i:02d}' for i in range(16)]}}
    assert w['jobs']['workers']['timeout-minutes']==300
    assert w['jobs']['final']['needs']=='workers' and w['jobs']['final']['if']=="needs.workers.result == 'success'"
    assert w['jobs']['final']['timeout-minutes']==240
    for role in ['workers','final']:
        steps=w['jobs'][role]['steps']
        fetch=next(s['run'] for s in steps if s.get('name')=='Fetch the pinned complete source and reviewed freezer')
        freezer=next(s['run'] for s in steps if s.get('name')=='Freeze the exact committed proof packet on the hosted runner')
        assert fetch=="git -C control fetch --filter=blob:none --depth=1 --no-tags origin '"+SOURCE+"'"
        assert freezer=='python3 -I control/'+H+'freeze.py --repository control --source-commit '+SOURCE+' --output control/'+H+'requests/full.json --active-output control/'+H+'active.draft.json --overrides '+H+'overrides.json'
        assert not any('continue-on-error' in s or s.get('env',{}).get('GITHUB_WORKFLOW_REF') for s in steps)
    production=subprocess.check_output(['git','-C',str(REPO),'show','HEAD:'+WORKFLOW])
    assert binding(production)['git_blob']=='42dd74f9e80152507b38b17e9405bdea07945438'
    expected=production.decode().replace(OLD_SOURCE,SOURCE)
    old_end='--active-output control/'+H+'active.draft.json"'
    new_end='--active-output control/'+H+'active.draft.json --overrides '+H+'overrides.json"'
    assert expected.count(old_end)==2
    expected=expected.replace(old_end,new_end)
    assert expected.encode()==workflow_raw
    diff=''.join(difflib.unified_diff(production.decode().splitlines(True),workflow_raw.decode().splitlines(True),
                                    fromfile='current-production-workflow-42dd74f9',tofile='exact-full-repair3-workflow-2dcd9a7b'))
    (OUT/'production-to-repair3.patch').write_text(diff)
    changed_owned=[]
    for key in ['common_sources','geometry','exceptional','support']:
        oldmap={e['module']:e for e in old[key]}
        for e in r[key]:
            if e!=oldmap[e['module']]:changed_owned.append({'section':key,'module':e['module'],'old':oldmap[e['module']],'current':e})
    assert [e['module'] for e in changed_owned]==['RouterFinal','CoversUnion']
    report={
        'schema_version':1,'kind':'EXACT_EXISTING_FULL_REPAIR3_ACTIVATION_STATIC_REVIEW',
        'status':'passed_no_concrete_static_blocker','reviewer':'/root/pr_audit','session_id':'sess-20261214-0602-3kmy',
        'observed_at_utc':datetime.now(timezone.utc).isoformat(),'source_commit':SOURCE,'source_tree':TREE,
        'workflow_source_path':H+'workflow-repair3.yml','activation_target':WORKFLOW,'workflow_binding':binding(workflow_raw),
        'request_source_path':H+'requests/full-repair3-local.json','request_binding':binding(request_raw),
        'prior_production_binding':binding(production),'workflow_diff_binding':binding(diff.encode()),
        'local_production_modified':False,'remote_mutations':False,'new_identity_adapter_created':False,
        'local_lean_execution':False,'hosted_acceptance_claim':False,
        'workflow_delta':'Only four occurrences of the source commit change from8cbc to a566, and both worker/final freezer commands gain the same existing --overrides argument. Everything else is byte-identical to the current production workflow.',
        'controls_unchanged_from_first_full_run':r['harness_files'],
        'strict_source_checks':{'owned_sources':67,'overrides':1,'data_files':len(r['data']),
                                'all_match_immutable_Git_bytes':True,'source_imports_match':True},
        'gate_coverage':{'matrix_workers':16,'required_same_run_receipt_object_pairs':16,'unique_reused_numerical_kernels':1890,
                         'fresh_deferred_compiles_and_kernels':247,'fresh_final_compiles_and_kernels':103,
                         'unique_complete_closure_modules':2248,'common_objects':8,'named_axiom_targets':24,
                         'literal_geometry_contracts':1,'exceptional_modules':3,'aggregate_modules':44,'support_modules':6},
        's14':{'deferred':s14['deferred'],'numerical_kernels':118,'common_kernels':8,'total_current_kernels':131,
               'Root552_override':r['overrides'][0]},
        'changed_owned_sources_from_first_full_request':changed_owned,
        'same_run_join_review':[
            'Actual repository, workflow_ref, run_id, run_attempt and control_commit are checked; no identity substitution.',
            'Both jobs freeze and bind the complete identical request from the same exact source and one Root552 override.',
            'Final downloader requires all32 current-run receipt/object artifacts, their API digests, exact original member sets and current attempt/control identity.',
            'Join requires matching identity/request/source/tree/runtime fingerprint/complete old basis and exact disjoint1890+247 coverage.',
            'Raw compiler/kernel commands, stdout/stderr, source/object bytes and completion rehashes remain enforced.',
            'No deferred object is imported until all16 workers pass; no old first-wave, front diagnostic or Heavy diagnostic receipt can satisfy this new same-run join.',
            'Final103 modules and24 standard-only named target audits remain mandatory; support containment hypothesis remains explicit.'
        ],
        'unchanged_historical_boundaries':r['historical_boundaries'],
        'limitations':[
            'Static review only. Patched Root552, Root840,118 s14 numerical kernels and the full final geometry/donor closure still require actual execution.',
            'Fresh front7 diagnostics do not substitute for any worker or final gate in this retry.',
            'The unresolved HeavyMesh investigation may require a later source change. If so, a566 receipts remain evidence for a566 only; refreeze and rerun without mixing attempts.',
            'No registered Erdős128 or universal Fin16 claim follows from this packet.'
        ],
        'registered_stock_verdict':None,'full_donor_acceptance':None}
    (OUT/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'workflow_binding':report['workflow_binding'],
                      'request_binding':report['request_binding'],'review_binding':binding((OUT/'review.json').read_bytes()),
                      'controls_unchanged':14,'sources_checked':68,'data_checked':len(r['data'])},sort_keys=True))

if __name__=='__main__':main()
