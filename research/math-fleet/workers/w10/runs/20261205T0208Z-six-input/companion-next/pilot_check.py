"""Replay the exact original four controls, timeout and retry, and polynomial classifications."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import json
import tarfile
from charts import calculate, classify_easy, six, r
from merge import files_in_manifest, merge, read
from plan_jobs import plan

here=Path(__file__).resolve().parent
scratch=TemporaryDirectory()
pilot=Path(scratch.name)/'final-pilot'
with tarfile.open(here/'pilot-artifacts.tar.gz','r:gz') as archive:
    archive.extractall(scratch.name,filter='data')
old=here.parent/'companion-shell5'
old_replay={tuple(x['vector']):x for x in read(old/'replay.json.gz')}
controls=[]
for j in range(4):
    ref=read(old/'charts'/f'00-{j}.json.gz')
    q=read(pilot/'control5/charts'/f'000-{j}.json.gz')
    for key in ('num','den','vector','tail','poles','integral'):
        assert q[key]==ref[key],key
    assert q['primary_checks']==ref['pell_checks']==q['primary_completed']
    for z,y in zip(q['replay'],old_replay[tuple(q['vector'])]['neighborhoods'],strict=True):
        for field in ('bits','cutoff','mid','sign_s'):
            assert z[field]==y[field]
        assert z['polynomial_signs']==y['interval_polynomial_signs']
        assert z['ordinary_checks']==y['ordinary_group_checks']
    controls.append(q['vector'])
pins=files_in_manifest(here/'SOURCE.sha256')
for name, archived in (('shell5_primary','run'),('shell5_replay','replay')):
    assert pins['vendor/'+name+'.py']==sha256((old/(archived+'.py')).read_bytes()).hexdigest()
reqs=plan(here/'launch.json')['include']
assert len(reqs)==24 and len({(q['level'],q['part']) for q in reqs})==24
with TemporaryDirectory() as temp:
    out=Path(temp)
    (out/'candidates').mkdir();(out/'checkpoints').mkdir()
    results={}
    for label,f,outcome in [('known',r.t,'known_polynomial_section'),
                            ('zero',r.F.zero,'constant_no_positive_new_mark'),
                            ('unclassified',r.t+1,'unresolved_polynomial_section')]:
        rec={};classify_easy(out,rec,f);assert rec['status']==outcome;results[label]=rec
    primal=calculate(out,(0,0,1),0,0)
    assert primal['status']=='known_polynomial_section' and primal['identity']=='companion_plus'
    try:
        six(out,(0,0,1,0),4,27,3)
    except AssertionError:
        assert not list((out/'candidates').iterdir())
    else:
        raise AssertionError('nonsquare candidate passed')
c=read(pilot/'cutoff/summary.json');rr=read(pilot/'retry/summary.json')
assert c['remaining_chart_ids']==rr['verified_chart_ids']==['0:0','0:1']
assert not rr['remaining_chart_ids'] and c['worker_events'][0]['status']=='vector_or_shard_time_limit'
v=merge([pilot/x for x in ('level6','level7','cutoff','retry')])
assert v['expected']==584 and v['verified']==5 and v['missing_count']==579
print(json.dumps(dict(source_sha256=pins,shell5_controls_matching_all_coefficients_bounds_and_integrals=controls,
    separated_primary_and_independent_neighborhoods_matched=8,plan_jobs=len(reqs),
    cutoff_and_retry_agree=c['remaining_chart_ids'],classification_controls=results,
    nonconstant_polynomial_control=primal['identity'],rejected_nonexample=True,
    production_chart_pilot={k:v[k] for k in ['expected','verified','missing_count','verified_by_level']},
    pilot_manifests={x:sha256((pilot/x/'SHA256SUMS').read_bytes()).hexdigest()
                     for x in ['control5','level6','level7','cutoff','retry']}),indent=2))
