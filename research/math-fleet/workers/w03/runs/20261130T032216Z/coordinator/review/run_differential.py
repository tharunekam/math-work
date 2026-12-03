#!/usr/bin/env python3
"""Independent differential/negative tests for the portable lease-only adapter.

The original checked-in Python planner is the oracle. This runner neither imports
nor edits implementation code in Python, and never invokes a network/write API.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import pathlib
import subprocess
import sys
from datetime import datetime, timedelta, timezone

sys.dont_write_bytecode = True

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parents[1] / 'open-math-agents'
DEFAULT_SOURCE = REPO / 'research/math-fleet/tools/coordination.py'
DEFAULT_FIXTURE = REPO / 'research/math-fleet/CONTROL.json'
DEFAULT_ADAPTER = ROOT.parent / 'adapter/coordinator_worker.js'
HEAD = 'c' * 40
NEW_HEAD = 'd' * 40
T0 = '2026-11-30T03:20:00.123456Z'
WORKER = 'w03'


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def first_difference(expected, observed, path='$'):
    if type(expected) is not type(observed):
        return f'{path}: type {type(expected).__name__} != {type(observed).__name__}'
    if isinstance(expected, dict):
        if expected.keys() != observed.keys():
            return f'{path}: keys {sorted(expected)} != {sorted(observed)}'
        for key in expected:
            if expected[key] != observed[key]:
                return first_difference(expected[key], observed[key], path + '.' + key)
    elif isinstance(expected, list):
        if len(expected) != len(observed):
            return f'{path}: lengths {len(expected)} != {len(observed)}'
        for index, value in enumerate(expected):
            if value != observed[index]:
                return first_difference(value, observed[index], f'{path}[{index}]')
    elif expected != observed:
        return f'{path}: expected {str(expected)[:240]!r}; observed {str(observed)[:240]!r}'
    return 'equal'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--adapter', type=pathlib.Path, default=DEFAULT_ADAPTER)
    parser.add_argument('--python-source', type=pathlib.Path, default=DEFAULT_SOURCE)
    parser.add_argument('--fixture', type=pathlib.Path, default=DEFAULT_FIXTURE)
    args = parser.parse_args()
    fixtures = ROOT / 'fixtures'
    fixtures.mkdir(parents=True, exist_ok=True)
    source_bytes = args.python_source.read_bytes()
    fixture_bytes = args.fixture.read_bytes()
    reference_path = fixtures / 'reference_coordination.py'
    reference_path.write_bytes(source_bytes)
    (fixtures / 'CONTROL.input.json').write_bytes(fixture_bytes)
    spec = importlib.util.spec_from_file_location('reference_coordination', reference_path)
    c = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(c)
    fixture = json.loads(fixture_bytes)
    cases = []
    golden = []

    def add(case, expected=None, reject=False, reason=''):
        cases.append(case)
        golden.append({'id': case['id'], 'expect': 'reject' if reject else 'accept',
                       'value': expected, 'reason': reason})

    def plan_case(name, state=None, action=None, raw=None, blob=None,
                  force_reject=False, reason=''):
        raw = raw if raw is not None else c.content(state)
        blob = blob if blob is not None else c.git_blob_sha(raw)
        case = {'id': name, 'method': 'plan', 'raw': raw, 'action': action,
                'blob': blob, 'head': HEAD}
        try:
            if c.git_blob_sha(raw) != blob:
                raise ValueError('snapshot blob mismatch')
            value = c.plan(json.loads(raw), action, blob, HEAD)
        except Exception as exc:
            add(case, reject=True, reason=reason or f'Python rejects: {type(exc).__name__}: {exc}')
            return None
        add(case, value, reject=force_reject,
            reason=reason if force_reject else 'exact Python plan parity')
        return value

    def verify_case(name, proposal, raw, blob=None, head=HEAD,
                    force_reject=False, reason=''):
        blob = blob or c.git_blob_sha(raw)
        case = {'id':name, 'method':'verifyProposal', 'raw':raw, 'proposal':proposal,
                'blob':blob, 'head':head}
        try:
            if c.git_blob_sha(raw) != blob:
                raise ValueError('snapshot blob mismatch')
            value = c.verify_proposal(proposal, json.loads(raw), blob, head)
        except Exception as exc:
            add(case, reject=True, reason=reason or f'Python rejects: {type(exc).__name__}: {exc}')
            return
        add(case, value, reject=force_reject, reason=reason or 'exact Python verify parity')

    def action(op='acquire', **kw):
        return {'op':op, 'now':T0, 'worker':WORKER, 'run_id':'independent-review-run', **kw}

    initial = c.initial_state(T0, ready=True)
    p = plan_case('acquire_empty', initial, action())
    acquired = p['proposed_state']
    generation = acquired['workers'][WORKER]['generation']
    lease = acquired['workers'][WORKER]['lease']
    token = {'worker_generation':generation}
    a = action('heartbeat', **token)
    plan_case('acquire_explicit_null_target', initial, action(target=None))
    plan_case('readiness_false', c.initial_state(T0), action())
    plan_case('busy_other_run', acquired, action(run_id='different-run'))
    plan_case('same_run_no_change', acquired, action())
    plan_case('heartbeat_same_instant', acquired, a)
    plan_case('heartbeat_later', acquired, {**a, 'now':'2026-11-30T03:29:59.999999Z'})
    plan_case('finish', acquired, action('finish', **token, reason='checkpoint complete'))
    plan_case('finish_reason_unicode', acquired,
              action('finish', **token, reason='Κλείσιμο — 已保存 🧮'))
    expiry = c.timepoint(lease['expires_at'])
    plan_case('heartbeat_one_microsecond_before_expiry', acquired,
              {**a, 'now':c.iso(expiry-timedelta(microseconds=1))})
    plan_case('heartbeat_exact_expiry_rejected', acquired, {**a,'now':c.iso(expiry)})
    plan_case('heartbeat_one_microsecond_after_expiry_rejected', acquired,
              {**a,'now':c.iso(expiry+timedelta(microseconds=1))})
    plan_case('acquire_at_exact_expiry', acquired,
              action(now=c.iso(expiry), run_id='successor-run'))
    successor = c.transition(acquired, action(now=c.iso(expiry), run_id='successor-run'))[0]
    for op in ('heartbeat','finish'):
        plan_case(f'stale_generation_{op}', successor,
                  action(op, now=c.iso(expiry), **token, reason='stale'))
        plan_case(f'wrong_run_{op}', acquired,
                  action(op, worker_generation=generation, run_id='wrong-run',reason='wrong'))
    plan_case('clock_regression_microsecond', acquired,
              {**a,'now':'2026-11-30T03:20:00.123455Z'})
    plan_case('missing_finish_reason', acquired, action('finish', **token))
    plan_case('empty_finish_reason', acquired, action('finish', **token, reason=''))
    for wid in ('w00','w11','__proto__','constructor','toString'):
        plan_case(f'unknown_worker_{wid}', initial, action(worker=wid))
    for run_id in ('',None,False,0):
        plan_case('invalid_run_'+repr(run_id), initial, action(run_id=run_id))

    # Exact live GitHub-derived fixture, captured immutably by this test run.
    fixture_now = c.iso(c.timepoint(fixture['updated_at']) + timedelta(seconds=1))
    idle = next(w for w,r in fixture['workers'].items() if not r['lease'])
    plan_case('live_registry_acquire_idle_worker', fixture,
              action(worker=idle, now=fixture_now))
    active = next(w for w,r in fixture['workers'].items()
                  if r['lease'] and c.live(r['lease'], c.timepoint(fixture_now)))
    plan_case('live_registry_busy_worker', fixture,
              action(worker=active,now=fixture_now))
    actual_lease = fixture['workers'][active]['lease']
    plan_case('live_registry_heartbeat_microseconds', fixture,
              action('heartbeat',worker=active,now=fixture_now,
                     run_id=actual_lease['run_id'],
                     worker_generation=actual_lease['worker_generation']))

    # Canonical serialization and hashing must preserve arbitrary valid Unicode
    # and Python lexical ordering even for JavaScript integer-index-like keys.
    unicode_state = copy.deepcopy(initial)
    unicode_state['metadata'] = {
        '2':'two', '10':'ten', '\ue000':'BMP sorts before supplementary',
        '\U00010000':'supplementary sorts after BMP',
        '__proto__':{'safe':'own data key'}, 'constructor':'ordinary data',
        'toString':'ordinary data', 'strings':['é','e\u0301','中文','🧮',
        '\u2028\u2029','\b\f\n\r\t\x00\x01','quote" backslash\\ slash/'],
        'empty_list':[], 'empty_object':{}, 'negative':-123, 'zero':0,
        'maximum_safe_integer':9007199254740991, 'truth':True, 'null':None}
    plan_case('unicode_and_numeric_key_state', unicode_state, action())
    for name,value in [('unicode_metadata',unicode_state['metadata']),
                       ('empty_object',{}),('empty_array',[]),('null',None),
                       ('minimum_safe_integer',-9007199254740991)]:
        add({'id':'content_'+name,'method':'content','input':value},c.content(value))
        add({'id':'digest_'+name,'method':'digest','input':value},c.digest(value))
    for name,value in [('empty',''),('ascii','abc'),('multi_block','abc'*1000),
                       ('unicode','é中文🧮\u2028\x00'),('actual_control',fixture_bytes.decode())]:
        add({'id':'git_blob_'+name,'method':'gitBlobSHA','input':value},c.git_blob_sha(value))
    for length in (1,2,3,47,48,49,55,56,57,63,64,65,119,120,127,128,129,255,256,257):
        value='x'*length
        add({'id':f'git_blob_padding_{length}','method':'gitBlobSHA','input':value},
            c.git_blob_sha(value))
        add({'id':f'state_digest_padding_{length}','method':'digest','input':value},
            c.digest(value))
    noncanonical = json.dumps(initial,ensure_ascii=False,separators=(',',':'))+'  \n'
    plan_case('noncanonical_snapshot_exact_blob', action=action(),raw=noncanonical)
    plan_case('noncanonical_snapshot_wrong_blob_rejected', action=action(),raw=noncanonical,
              blob=c.git_blob_sha(c.content(initial)))

    # Other workers' exact target leases and unresolved publication intents survive
    # a supported worker-only transition without weakening validation.
    target_id = 'Independent.OtherTarget.R1.H1'
    other_owner = c.shard(target_id)
    target_state = c.transition(initial, action(worker=other_owner,run_id='target-owner',
                                               target=target_id))[0]
    free_worker = next(w for w in c.WORKERS if w != other_owner)
    target_state['targets'][target_id]['publish_intent'] = {
        'state':'authorized','nonce':'unresolved-intent-12345','expires_at':T0}
    plan_case('preserve_other_target_and_publication_intent', target_state,
              action(worker=free_worker))
    for op in ('acquire','heartbeat','finish'):
        original_action = action(op,worker=other_owner,run_id='target-owner',
          worker_generation=1,target=target_id,target_generation=1,reason='test')
        plan_case('reject_selected_target_lease_'+op,target_state,original_action,
                  force_reject=True,reason='intentional worker-only adapter restriction')
    plan_case('reject_selected_target_lease_expired', target_state,
              action(worker=other_owner,now='2026-11-30T06:00:00Z',run_id='new-run'),
              force_reject=True,reason='no expired exact-target cleanup through restricted adapter')
    plan_case('reject_acquire_exact_target',initial,
              action(worker=other_owner,target=target_id),force_reject=True,
              reason='exact-target admission intentionally unsupported')
    plan_case('reject_target_generation_even_null',initial,
              action(target_generation=None),force_reject=True,
              reason='exact-target fence field prohibited in restricted adapter')
    for op in ('take','release_target','record','authorize_publish','reconcile_publish',
               'reassign','observe_acceptance','activate','unsupported'):
        plan_case('unsupported_operation_'+op,acquired,
                  action(op,**token,reason='test'),force_reject=True,
                  reason='proof/publication and other unsupported transitions denied')
    broken=copy.deepcopy(target_state)
    broken['targets'][target_id]['lease']['run_id']='orphan'
    plan_case('orphan_other_target_lease_rejected',broken,action(worker=free_worker))
    broken=copy.deepcopy(target_state)
    broken['workers'][other_owner]['lease']['expires_at']='2026-11-30T04:50:00.123457Z'
    plan_case('target_expiry_backlink_mismatch_rejected',broken,action(worker=free_worker))

    # Malformed states and strict numeric/string domain boundaries.
    mutations=[('bool_revision',lambda s:s.update(revision=True)),
      ('negative_revision',lambda s:s.update(revision=-1)),
      ('invalid_schema',lambda s:s.update(schema_version=2)),
      ('unexpected_config',lambda s:s['config'].update(worker_count=11)),
      ('missing_worker',lambda s:s['workers'].pop('w10')),
      ('extra_worker',lambda s:s['workers'].update(w11={'generation':0,'lease':None})),
      ('bool_generation',lambda s:s['workers'][WORKER].update(generation=True)),
      ('negative_generation',lambda s:s['workers'][WORKER].update(generation=-1)),
      ('invalid_deployment',lambda s:s['deployment'].update(ready='true')),
      ('invalid_updated_at',lambda s:s.update(updated_at='2026-02-30T00:00:00Z')),
      ('bad_assignment_worker',lambda s:s['assignments'].update(Example='w11')),
      ('bad_assignment_target',lambda s:s['assignments'].update({'bad/path':'w01'}))]
    for name,mutate in mutations:
        s=copy.deepcopy(initial);mutate(s)
        plan_case(name,s,action())
    invalid_record=copy.deepcopy(target_state)
    invalid_record['targets'][target_id]['record']={'stage':'invented'}
    plan_case('invalid_retained_record_stage',invalid_record,action(worker=free_worker))
    raw_initial=c.content(initial)
    for name,raw in [
      ('unsafe_integer',raw_initial.replace('"revision": 0','"revision": 9007199254740992')),
      ('fractional_number',raw_initial.replace('"revision": 0','"revision": 0.0')),
      ('exponent_number',raw_initial.replace('"revision": 0','"revision": 0e0')),
      ('duplicate_key','{"revision":999,'+raw_initial.lstrip()[1:]),
      ('escaped_duplicate_key','{"\\u0072evision":999,'+raw_initial.lstrip()[1:]),
      ('lone_surrogate','{"metadata":"\\ud800",'+raw_initial.lstrip()[1:]),
      ('null_root','null'),('array_root','[]'),('truncated_json',raw_initial[:-4]),
      ('trailing_json',raw_initial+'{}')]:
        plan_case('reject_raw_'+name,raw=raw,action=action(),force_reject=True,
                  reason='malformed or unsupported JSON domain rejected safely')
    unsafe_evidence=copy.deepcopy(initial);unsafe_evidence['metadata']={'measure':1.5}
    plan_case('reject_fractional_retained_evidence',unsafe_evidence,action(),force_reject=True,
              reason='fractional/exponent JSON values deliberately unsupported')
    for field in ('revision','worker_generation'):
        s=copy.deepcopy(initial)
        if field=='revision':s['revision']=9007199254740991
        else:s['workers'][WORKER]['generation']=9007199254740991
        plan_case('reject_counter_overflow_'+field,s,action(),force_reject=True,
                  reason='transition must not exceed exact JavaScript integer domain')
    for value in ('not-a-time','2026-02-30T00:00:00Z','2026-11-30T03:20:00',
                  '2026-11-30T03:20:60Z','2026-11-30T03:20:00+24:00'):
        plan_case('invalid_action_time_'+value,initial,action(now=value))

    # Exact time normalization independent of transition logic.
    times=['1970-01-01T00:00:00Z','1969-12-31T23:59:59.999999Z',
      '0001-01-01T00:00:00Z','9999-12-31T23:59:59.999999Z',
      '2024-02-29T23:59:59.000001Z','2026-11-30T03:20:00.123456Z',
      '2026-11-30T03:20:00.123456789Z','2026-11-30T03:20:00.1Z',
      '2026-11-30T03:20:00.123456+05:30','2026-11-30T03:20:00.123456-06:00',
      '2026-11-30T03:20:00+05:30:15.123456','2026-11-30T03:20:00-05:30:15.123456',
      '2026-11-30T03:20Z','2026-11-30T03:20:00+00:00']
    # The adapter documents BigInt microseconds from proleptic Gregorian year 1;
    # only the origin is adapter-specific. Python remains the UTC/calendar oracle.
    epoch=datetime(1,1,1,tzinfo=timezone.utc)
    for index,stamp in enumerate(times):
        dt=c.timepoint(stamp);delta=dt-epoch
        microseconds=(delta.days*86400+delta.seconds)*1000000+delta.microseconds
        add({'id':f'timepoint_{index}','method':'timepoint','input':stamp},str(microseconds))
        add({'id':f'iso_{index}','method':'iso','input':str(microseconds)},c.iso(dt))
    for stamp in ['2026-11-30T08:50:00.123456+05:30',
                  '2026-11-29T21:20:00.123456-06:00']:
        plan_case('timezone_plan_'+stamp,initial,action(now=stamp))

    # Event truncation must be exact and retain only the newest hundred entries.
    many=copy.deepcopy(initial)
    many['events']=[{'revision':i,'at':T0,'op':'test','worker':'w01',
                     'run_id':str(i),'target':None} for i in range(150)]
    many['revision']=150
    plan_case('event_log_bounded_to_100',many,action())

    # CAS snapshot binding / proposal tampering, including same blob on new head.
    raw=c.content(initial)
    verify_case('verify_valid_proposal',p,raw)
    verify_case('verify_changed_branch_same_control',p,raw,head=NEW_HEAD)
    verify_case('verify_wrong_raw_blob',p,raw+' ',blob=c.git_blob_sha(raw))
    verify_case('verify_after_competing_commit',p,c.content(acquired),head=NEW_HEAD)
    edits=[('state',lambda q:q['proposed_state'].update(revision=999)),
      ('content',lambda q:q.update(proposed_content=q['proposed_content']+' ')),
      ('result',lambda q:q['result'].update(changed=False)),
      ('action',lambda q:q['action'].update(run_id='changed')),
      ('requires',lambda q:q['requires'].update(state_revision=999)),
      ('confirmation',lambda q:q['confirmation'].update(control_blob_sha='0'*40)),
      ('protocol',lambda q:q.update(protocol='skip CAS')),
      ('extra',lambda q:q.update(extra=True))]
    for name,edit in edits:
        changed=copy.deepcopy(p);edit(changed)
        verify_case('reject_proposal_tamper_'+name,changed,raw)

    cases_path=fixtures/'cases.json'
    golden_path=fixtures/'python-golden.json'
    cases_path.write_text(json.dumps(cases,ensure_ascii=True,indent=2)+'\n')
    golden_path.write_text(json.dumps(golden,ensure_ascii=True,indent=2)+'\n')
    metadata={'reference_source':str(args.python_source),
       'reference_source_sha256':sha256(source_bytes),
       'reference_source_git_blob':c.git_blob_sha(source_bytes.decode()),
       'snapshot_source':str(args.fixture),'snapshot_revision':fixture['revision'],
       'snapshot_sha256':sha256(fixture_bytes),'snapshot_git_blob':c.git_blob_sha(fixture_bytes.decode()),
       'case_count':len(cases),'adapter':str(args.adapter),
       'adapter_sha256':sha256(args.adapter.read_bytes()) if args.adapter.exists() else None,
       'no_network_or_remote_writes':True}
    (fixtures/'MANIFEST.json').write_text(json.dumps(metadata,indent=2)+'\n')
    if not args.adapter.exists():
        print(json.dumps({'status':'fixtures_ready_adapter_missing',**metadata},indent=2));return 2
    proc=subprocess.run(['node',str(ROOT/'run_js_cases.cjs'),str(args.adapter),str(cases_path)],
                        text=True,capture_output=True,timeout=180)
    (ROOT/'node.stderr.log').write_text(proc.stderr)
    if proc.returncode:
        print(proc.stderr,file=sys.stderr);return proc.returncode
    (ROOT/'js-results.json').write_text(proc.stdout)
    observed=json.loads(proc.stdout)
    failures=[]
    for expected,actual in zip(golden,observed['results'],strict=True):
        if expected['id']!=actual['id']:
            failures.append({'id':expected['id'],'reason':'test order/id mismatch'});continue
        if not actual['inputsUnchanged']:
            failures.append({'id':expected['id'],'reason':'adapter mutated input'});continue
        if expected['expect']=='reject':
            if actual['ok']:
                failures.append({'id':expected['id'],'reason':'unsafe or unsupported input accepted',
                                 'expected_reason':expected['reason']})
        elif not actual['ok']:
            failures.append({'id':expected['id'],'reason':'valid supported case rejected',
                             'error':actual['error']})
        elif expected['value']!=actual['value']:
            failures.append({'id':expected['id'],'reason':'Python parity mismatch',
                             'difference':first_difference(expected['value'],actual['value'])})
    result={'status':'pass' if not failures else 'fail','tests':len(cases),
      'passed':len(cases)-len(failures),'failed':len(failures),'failures':failures,
      'capabilities':observed['capabilities'],'provenance':metadata,
      'coverage':['full Python proposal/content/hash parity','real GitHub-derived registry snapshot',
        'exact expiry, microseconds, timezone offsets','generation/run fencing and overlap',
        'preserved other-worker target records and publication intent',
        'unsupported proof/target/publication operations denied','strict JSON and Unicode hashing',
        'immutable snapshot and branch-head binding','proposal tamper rejection',
        'input nonmutation','event retention limit'],
      'limitations':['Node VM approximates bare V8; native functions.exec test is separate',
        'No GitHub transport mutations or live CAS race exercised',
        'Fail-closed subset intentionally rejects some valid Python inputs']}
    (ROOT/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
    return 0 if not failures else 1


if __name__=='__main__':
    raise SystemExit(main())
