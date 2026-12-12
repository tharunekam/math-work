#!/usr/bin/env python3
"""Summarize authenticated measurements. SESSION_ID: sess-20261211-2255-82f0."""
from pathlib import Path
import datetime
import hashlib
import json
import math
import zipfile

R=Path('/workspace/scratch/91ecf0fdc17d/proofscope-82f0')
D=Path('/workspace/scratch/91ecf0fdc17d/upstream-audit-82f0/session-82f0/full-run-48927245556/final')
P=R/'verification/erdos128/session-82f0/shards/full/receipts/48927245556'
SESSION='sess-20261211-2255-82f0'

def read(p): return json.loads(p.read_bytes())
def bind(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(p,j): p.write_bytes((json.dumps(j,sort_keys=True,indent=2)+'\n').encode())
def statistics(v): return {'count':len(v),'total_seconds':round(math.fsum(v),6),'minimum_seconds':min(v),'maximum_seconds':max(v)}

final=read(D/'authenticated-receipt.json')
assert final['status']=='AUTHENTICATED_FULL_D1_DONOR_AND_FOUR_ROWS_PASS'
assert final['total_compile_and_kernel_pairs']==1977 and final['total_named_axiom_targets']==5136
plan=read(R/'verification/erdos128/session-82f0/shards/full/plans/full-d1.json')
all_cells=[]; common=None; leaves=[]; shard_stats=[]; profiles=[]
for spec in plan['shards']:
    sid=spec['id']; q=P/sid; audit=read(q/'authenticated-receipt.json')
    assert bind((q/'authenticated-receipt.json').read_bytes())==final['shards'][sid]['audit']
    assert audit['status']=='AUTHENTICATED_FULL_SHARD_PASS_CONDITIONAL_ONLY'
    assert audit['exact_cell_ids']==spec['cell_ids']; all_cells+=audit['exact_cell_ids']
    profile=read(q/'timing-and-object-profile.json'); measured=read(q/'measured-shard-footprint.json')
    data=profile['modules']; local_common=[m for m in data if m['module'] in plan['common_modules']]
    current={m['module']:{k:m[k] for k in ['bytes','sha256','git_blob']} for m in local_common}
    assert len(current)==13 and (common is None or common==current)
    common=current
    local_leaves=[m for m in data if m['module'].startswith('E128Session82f0.FullExplicit.Baseline.Cell')]
    assert len(local_leaves)==len(spec['cell_ids'])
    assert sum(x['bytes'] for x in local_leaves)==measured['leaf_objects']['total_bytes']
    leaves+=local_leaves;profiles+=data
    shard_stats.append({'id':sid,'leaf_count':len(local_leaves),
                        'leaf_object_bytes':sum(x['bytes'] for x in local_leaves),
                        'shared_foundation_bytes':sum(x['bytes'] for x in local_common),
                        'strict_kernel_pairs':len(data),'named_axiom_targets':len(audit['named_axioms']),
                        'receipt_artifact':audit['artifacts']['receipt'],
                        'object_artifact':audit['artifacts']['objects'],
                        'source_command_seconds':measured['source_git_show_command_seconds'],
                        'authenticated_receipt':bind((q/'authenticated-receipt.json').read_bytes()),
                        'measurement':bind((q/'measured-shard-footprint.json').read_bytes())})
assert len(all_cells)==len(set(all_cells))==1694
assert set(all_cells)=={'baseline:'+str(i) for i in range(1694)}
assert len({x['module'] for x in leaves})==1694
final_profile=read(D/'timing-and-object-profile.json')
final_modules=final_profile['modules'];assert len(final_modules)==59
assert len(profiles)==1918 and len(profiles)+len(final_modules)==1977
assert sum(x['bytes'] for x in leaves)==final_profile['serialized_leaf_object_bytes']
assert sum(x['bytes'] for x in common.values())==final_profile['serialized_common_object_bytes']
with zipfile.ZipFile(D/'receipt.zip') as z:
    verdict=json.loads(z.read('proof/verdict.json'))
    assert bind(z.read('proof/verdict.json'))==final['verdict']
    guard=z.read('proof/objects/E128Expected82f0.lean')
    assert bind(guard)['sha256']==final['source_guard_sha256']
    start=datetime.datetime.fromisoformat(verdict['started_at_utc'])
    end=datetime.datetime.fromisoformat(verdict['ended_at_utc'])
summary={
 'session_id':SESSION,'kind':'AUTHENTICATED_FULL_D1_COVERAGE_AND_MEASURED_FOOTPRINT',
 'observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'run_id':48927245556,'activation_head':final['activation_head'],
 'source_commit':final['source_commit'],'source_tree':final['source_tree'],
 'published_source_base':final['source_base_commit'],'final_receipt':bind((D/'authenticated-receipt.json').read_bytes()),
 'original_final_artifacts':final['artifacts'],'plan':final['plan'],
 'exact_coverage':{'unique_leaf_count':1694,'leaf_ids':'baseline:0 through baseline:1693, each exactly once',
                   'shards':16,'shared_foundations':13,'distinct_imported_source_objects':1707,
                   'branch_groups':55,'all_1693_branch_obligations_discharged_in_final_source':True,
                   'shard_strict_kernel_pairs':1918,'final_strict_kernel_pairs':59,'total_strict_kernel_pairs':1977,
                   'shard_named_axiom_targets':5130,'final_named_axiom_targets':6,'total_named_axiom_targets':5136},
 'objects':{'leaf_bytes':sum(x['bytes'] for x in leaves),'shared_foundation_bytes_once':sum(x['bytes'] for x in common.values()),
            'imported_unique_bytes':final_profile['serialized_imported_object_bytes'],
            'new_final_object_bytes':sum(x['bytes'] for x in final_modules),
            'maximum_single_leaf':{k:max(leaves,key=lambda x:x['bytes'])[k] for k in ['module','bytes','sha256','git_blob']},
            'original_shard_objects_zip_bytes_total':sum(x['object_artifact']['bytes'] for x in shard_stats),
            'original_shard_receipt_zip_bytes_total':sum(x['receipt_artifact']['bytes'] for x in shard_stats),
            'serialization_is_not_peak_RSS':True,'no_local_olean_extraction':True,
            'shard_guard_objects_not_exported_or_counted_in_imports':True},
 'timings':{'leaf_strict_compile':statistics([m['seconds']['strict_compile'] for m in leaves]),
            'leaf_fresh_kernel':statistics([m['seconds']['fresh_kernel'] for m in leaves]),
            'all_shard_strict_compile':statistics([m['seconds']['strict_compile'] for m in profiles]),
            'all_shard_fresh_kernel':statistics([m['seconds']['fresh_kernel'] for m in profiles]),
            'final_strict_compile':statistics([m['seconds']['strict_compile'] for m in final_modules]),
            'final_fresh_kernel':statistics([m['seconds']['fresh_kernel'] for m in final_modules]),
            'final_driver_wall_seconds':(end-start).total_seconds(),
            'sum_of_parallel_command_times_is_not_wall_time':True},
 'final_named_axioms':final['final_named_axioms'],'literal_guard':bind(guard),
 'scope':final['scope'],'full_D1_donor_and_four_rows_proved':True,'registered_stock_verdict':None,
 'shards':shard_stats,
}
target=P/'final'
report=target/'coverage-and-measured-footprint.json';dump(report,summary)
script=target/'summarize_full_d1.py';script.write_bytes(Path(__file__).read_bytes())
manifest_path=target/'archive-manifest.json';manifest=read(manifest_path)
for p in [report,script]:
    assert all(f['path']!=p.name for f in manifest['files'])
    manifest['files'].append({'path':p.name,**bind(p.read_bytes())})
dump(manifest_path,manifest)
ready_path=D/'archive-ready.json';ready=read(ready_path)
ready['files']=[f for f in ready['files'] if f['path']!=str(manifest_path.relative_to(R))]
ready['files'] += [{'path':str(p.relative_to(R)),**bind(p.read_bytes())} for p in [report,script,manifest_path]]
dump(ready_path,ready)
print(json.dumps({'ready':str(ready_path),'files':len(ready['files']),'bytes':sum(x['bytes'] for x in ready['files']),
                  'report':bind(report.read_bytes()),'objects':summary['objects'],'timings':summary['timings']},indent=2))
