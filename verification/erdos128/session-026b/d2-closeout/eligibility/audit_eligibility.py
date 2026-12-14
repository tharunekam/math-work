#!/usr/bin/env python3
"""Read-only audit of captured E128 eligibility metadata; never accepts a proof."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

ROOT = Path(__file__).resolve().parent
SESSION = 'sess-20261214-0607-026b'
HEAD = '36ca09f5d8f4bedf3b734bea01cc4058dfff4dda'
OWNER = 'sess-20261214-0559-941d'
LAST = '626922b236d57f880c97b8fd64264cd9b5b9e0d0'
OBSERVED = '2026-12-14T12:12:12Z'
checks = []

def check(label, condition):
    checks.append({'label': label, 'passed': bool(condition)})
    if not condition:
        raise ValueError(label)

def data(name):
    return json.loads((ROOT / name).read_bytes())

def binding(name):
    raw = (ROOT / name).read_bytes()
    return {'path': name, 'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def main():
    claim, plan = data('claim-941d.json'), data('plan-full-d2.json')
    history, ref = data('current-history.json'), data('current-ref.json')
    run, jobs, artifacts = data('actual-run.json'), data('actual-jobs.json'), data('actual-artifacts.json')
    index, partial = data('original-archive-index.json'), data('partial-progress.json')
    request, pins = data('assembly-request.json'), data('pins.json')
    check('captured exact current ref', ref['object']['sha'] == HEAD)
    check('history starts at captured ref', history[0]['sha'] == HEAD)
    own = [x for x in history if OWNER in x['commit']['message']]
    check('latest owner commit matches exact published checkpoint', own[0]['sha'] == LAST)
    check('latest owner timestamp', own[0]['commit']['committer']['date'] == '2026-12-14T11:19:31Z')
    age = (datetime.fromisoformat(OBSERVED.replace('Z','+00:00')) - datetime.fromisoformat(own[0]['commit']['committer']['date'].replace('Z','+00:00'))).total_seconds()
    check('owner has no shared push for more than30minutes in captured history', age > 1800)
    check('exact active claim scope', claim['session_id'] == OWNER and claim['scope'] == 'd2_full_receipt_closeout_941d')
    check('claim still pending', claim['acceptance'] is False and claim['status'] == 'CLAIMED_ORIGINAL_ARTIFACT_CLOSEOUT')
    check('host extension still preparation only', claim['hosted_receipt_only_extension']['status'] == 'CONTROLS_IN_PREPARATION_NOT_ACTIVATED')
    absent = ['workflow-941d-1212.json','final-active-941d-1212.json']
    for name in absent:
        check('exact404 '+name, data(name)['structuredContent']['error_data']['status'] == '404')
    check('only capacity reader in941d finaldirectory', [x['name'] for x in data('directory-final-941d.json')] == ['inspect_zip_ranges.py'])
    check('no941d receipt workflow among20 observedbranchruns', not any('receipt-closeout-session-941d' in x['path'] for x in data('current-workflow-runs.json')['workflow_runs']))
    check('original run terminal success', run['id'] == 49250059132 and run['run_attempt'] == 1 and run['status'] == 'completed' and run['conclusion'] == 'success')
    check('original run exact activation', run['head_sha'] == '557df7a130380f9fa441082580f8239fcf2c6bf9' and run['workflow_id'] == 453243960)
    check('all26 actualjobs successful', jobs['total_count'] == len(jobs['jobs']) == 26 and all(x['status'] == 'completed' and x['conclusion'] == 'success' for x in jobs['jobs']))
    check('exact24shard jobnames', sorted(x['name'] for x in jobs['jobs'] if x['name'].startswith('shards ')) == [f'shards (s{i:02d})' for i in range(24)])
    check('exactassembly/archivejobs', {(x['name'],x['id']) for x in jobs['jobs'] if not x['name'].startswith('shards ')} == {('assembly',151545443928),('archive',151556251296)})
    check('exact50actualartifacts', artifacts['total_count'] == len(artifacts['artifacts']) == 50)
    amap = {x['id']: x for x in artifacts['artifacts']}
    check('allartifactIDs unique', len(amap) == 50)
    check('allartifacts same original activation and available', all(x['expired'] is False and x['workflow_run']['id'] == run['id'] and x['workflow_run']['head_sha'] == run['head_sha'] for x in amap.values()))
    check('durableindex25rawreceipts', len(index['raw_artifacts']) == 25)
    for row in index['raw_artifacts']:
        current = amap[row['artifact']['id']]
        check('indexmatchesactual '+str(current['id']), current['name'] == row['artifact']['name'] and current['size_in_bytes'] == row['bytes'] and current['digest'] == 'sha256:'+row['sha256'])
    receipts = [x for x in amap.values() if '-receipt-' in x['name']]
    objects = [x for x in amap.values() if '-objects-' in x['name']]
    check('25receipt/25object roles', len(receipts) == len(objects) == 25)
    check('exactreceiptZIPbytes', sum(x['size_in_bytes'] for x in receipts) == 254127728)
    check('exactobjectZIPbytes', sum(x['size_in_bytes'] for x in objects) == 453218150)
    check('planexactblobandSHA', binding('plan-full-d2.json')['git_blob'] == '4d1334cabcf5a0a03205007ad3201ff4691a59c1' and binding('plan-full-d2.json')['sha256'] == 'ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4')
    check('exactassemblyrequestbinding', {k:binding('assembly-request.json')[k] for k in ('bytes','sha256','git_blob')} == {k:plan['assembly']['request'][k] for k in ('bytes','sha256','git_blob')})
    check('exactliteralcontractbytes', {k:binding('E128Expected46fb.lean')[k] for k in ('bytes','sha256','git_blob')} == {k:request['contract'][k] for k in ('bytes','sha256','git_blob')})
    check('sourcecommitandtreefrozen', request['source_commit'] == plan['source_commit'] == 'f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c' and request['source_tree'] == plan['source_tree'] == 'f92fd0bb21e6f80529a1d83eb52ae81f64b833d5')
    check('originalemptyseed retained', plan['seed_path'] == [] and plan['whole_domain_binding'] is True)
    leaves = [n for shard in plan['shards'] for n in shard['leaf_ids']]
    check('1272distinctleaves', len(leaves) == len(set(leaves)) == 1272)
    check('eachshard53leaves', len(plan['shards']) == 24 and all(len(s['leaf_ids']) == 53 for s in plan['shards']))
    check('assembly1329modules7data1286imports43fresh', (len(request['modules']),len(request['data']),len(plan['assembly']['imported_modules']),len(plan['assembly']['new_modules'])) == (1329,7,1286,43))
    check('final1314namedtargets', len(request['borrowed_theorems'])+len(request['theorems'])+len(request['contract']['theorems']) == 1314)
    check('fiveindependentoriginalcontracts', len(request['contract']['theorems']) == 5)
    check('prior13shards retained', partial['complete_shards'] == ['s01','s02','s03','s05','s06','s08','s11','s12','s15','s16','s17','s19','s20'])
    check('priorpartialscope explicit', partial['full_D2_donor_proved'] is False and partial['final_assembly_pending'] is True and partial['object_body_authentication_pending'] is True)
    check('original allowed axioms', pins['allowed_axioms'] == ['propext','Classical.choice','Quot.sound'])
    for name, expected in [('receipt-only-authenticator.py','0c0701aee264452fd47730e7698c1b79136daef2'),('authenticate_shard_receipt.py','e7a6b14dba6e5c8793c986f867ad8586628122cf'),('memory_evidence.py','d591da4581f19c03f62ca2cab490b64270bafe04'),('bundles.py','65c1622a6310a44e911fb488bc871982daabd6e3')]:
        check('exactreader '+name, binding(name)['git_blob'] == expected)
    check('twoexact941dledgerparagraphs preserved', all(s in (ROOT/'SWARM_STATE.md').read_text() for s in (ROOT/'exact-941d-ledger-sections.md').read_text().split('### ')[1:] if s))
    roles = [f's{i:02d}' for i in range(24)]
    report = {
        'schema_version':1,'observer_session':SESSION,'observed_utc':OBSERVED,
        'status':'STALE_RECEIPT_CLOSEOUT_ELIGIBLE_PENDING_FRESH_ATOMIC_CLAIM',
        'branch':'swarm/problem-Erdos128.erdos_128','observed_head':HEAD,
        'owner':OWNER,'latest_owner_commit':LAST,'latest_owner_commit_utc':'2026-12-14T11:19:31Z','age_seconds_at_observation':age,
        'existing_scope':claim['scope'],'suggested_successor_scope':'d2_full_receipt_closeout_026b',
        'proposed_owned_paths':['verification/erdos128/session-026b/d2-closeout/','.github/workflows/erdos128-d2-receipt-closeout-session-026b.yml'],
        'preserve':['all46fb original proof and earlier authorship','941d original receipt/provenance review credit','46fb separate D0 scope','3kmy fin10_geometry_closure_3kmy','3kmy fin10_sparse_half_endpoint_3kmy','3kmy fin10_59_support_lift_3kmy'],
        'original_run':{'id':run['id'],'attempt':1,'activation':run['head_sha'],'workflow':run['workflow_id'],'conclusion':run['conclusion'],'assembly_job':151545443928,'archive_job':151556251296,'successful_jobs':26},
        'original_final_artifact':amap[16738407374],'original_final_objects_artifact':amap[16737829343],
        'remaining_unread_shards':[s for s in roles if s not in partial['complete_shards']],
        'already_authenticated_partial_shards':partial['complete_shards'],
        'required_counts':{'distinct_leaves':1272,'all_strict_compile_kernel_pairs':1676,'all_named_reports':11010,'final_new_pairs':44,'final_named_reports':1314,'final_imported_modules':1286,'final_source_modules':1329,'final_data_inputs':7,'literal_contracts':5,'final_expected_proof_raw_commands':1472},
        'source_materialization':data('source-request.json'),
        'missing_published_controls':['.github/workflows/erdos128-d2-receipt-closeout-session-941d.yml','verification/erdos128/session-941d/d2-closeout/coordination/final-active.json','verification/erdos128/session-941d/d2-closeout/final/controls/'],
        'blocker':'Receipt engineering and local capacity only; no failed original D2 proof job found. Final receipt auditor has not been published. Existing original shard readers cannot authenticate final receipt without a new independently reviewed adapter.',
        'source_boundary':'Derived f51b source commit is content-addressed Git materialization from original archive/base, not a remote ref. Preserve its materialization report, source bytes, exact tree/commit payload and all control pins.',
        'invocations':{
            'existing_shard_reader':['python3','-I','receipt-only-authenticator.py','--artifact','ORIGINAL_SHARD_ZIP','--metadata','ACTUAL_ARTIFACT_JSON','--role','sXX','--extract','FRESH_EXTRACTION_DIR','--output','FRESH_REPORT_JSON'],
            'existing_memory_reader':['python3','-I','authenticate_shard_receipt.py','--root','SHARD_DIRECTORY_WITH_artifact.zip_AND_artifact-metadata.json','--shard','sXX','--plan','EXACT_PLAN_PATH'],
            'memory_reader_portability_note':'The immutable memory wrapper hardcodes its old control root. Do not silently relocate or rewrite it; independently review any transport-only path adaptation.',
            'final_reader':'Not yet implemented or activated. Must preserve frozen bundles.authenticate_proof(..., assembly=True), authenticate_environment, authenticate_materialization and exact manifest/source/contract bindings; do not call original final_receipt.py without original object bundles.'},
        'proof_acceptance_by_this_audit':False,'object_bodies_downloaded_or_rehashed':False,'archive_payloads_downloaded':False,'lean_or_kernel_executed':False,'remote_mutations':False,'ownership_claimed':False,
        'next_steps':['Parent re-fetches exact current ledger/history before atomic successor claim, records stale transfer and immediately verifies ownership.','Prepare and independently review a read-only hosted receipt adapter with frozen parser closure, exact original run/job/artifact pins and complete ZIP/CRC/member inventories. It must not execute receipt code, run Lean, or mutate Git.','Reconcile the13 prior shard reports and authenticate remaining11 original shard receipts. Authenticate original final receipt sources,1472 proof commands,44 compiler/kernel pairs,1314 named standard-only reports,five original literal contracts, runtime and materialization records.','Bind all24 shard manifests to actual original artifact digests, reconstruct exact1286 same-run imported object metadata union and compare final unchanged object hashes. Keep object-body reauthentication false unless original bodies actually read.','Only after actual reviewed success publish precise donor/rows1/4 completion and release the adopted receipt scope. RegisteredH2, wholeE128, stock, PR and leaderboard remain separate.'],
        'checks':checks,'checked_count':len(checks),'all_checks_passed':True,
        'files':[binding(p.name) for p in sorted(ROOT.iterdir()) if p.is_file() and p.name not in ('eligibility.json','inventory.json')]
    }
    out=ROOT/'eligibility.json'
    if out.exists():raise FileExistsError(out)
    out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'checks':len(checks),'report':binding('eligibility.json'),'bytes_materialized':sum(x['bytes'] for x in report['files'])},sort_keys=True))

if __name__ == '__main__':main()
