"""Independent binding of the next immutable request, without dispatch or Lean."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import importlib.util
import json

BASE=Path('/workspace/scratch/860df6b767a1')
OUT=BASE/'target-analysis/w08-native-next'
def sha(raw): return hashlib.sha256(raw).hexdigest()
def info(p):
    raw=p.read_bytes()
    return {'path':str(p),'bytes':len(raw),'sha256':sha(raw)}
adapter=BASE/'open-math-agents/research/math-fleet/workers/w08/helper-verifier/verify.py'
assert sha(adapter.read_bytes())=='b8bbfc9c6580f1dee4e75bf8044f1c204348c2073158ebcc2d8427670b3d8823'
spec=importlib.util.spec_from_file_location('batch2_binding_adapter',adapter)
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
raw=(OUT/'request.json').read_bytes()
assert sha(raw)=='75f0f89abef44c2751a325b18594f7533f78dd608a453ab05f077951fa180942'
req=v.validate_request(raw)
key=v.verification_key(req)
assert key=='c87863d9dd06a20a17a7563c1ce242f0bd0900194257b845b97b2cad179f4442'
remote=json.loads((OUT/'INDEPENDENT_REMOTE_INPUTS.json').read_text())
assert remote['commit']=='c5eb653ac334bded6f9404470ce69dafd111f849'
assert remote['tree']['sha']=='3bdeb31733669afc8af9c4b2223d6dd85a831ffa'
tree={x['path']:x for x in remote['tree']['tree']}
remote_text={x['path']:x['text'] for x in remote['inputs']}
prior_req=json.loads((BASE/'target-analysis/w08-native-run1/evidence/request.json').read_text())
prior_result=json.loads((BASE/'target-analysis/w08-native-run1/evidence/result.json').read_text())
success_ids={x['id'] for x in prior_result['helpers'] if x['status']=='kernel_checked'}
success_pairs={(x['source']['sha256'],x['guard']['sha256']) for x in prior_req['helpers'] if x['id'] in success_ids}
success_names={d['name'] for x in prior_req['helpers'] if x['id'] in success_ids for d in x['declarations']}
expected=[
 ('MersenneAlignedWindowObstruction.v3.lean','MERSENNE_ALIGNED_OBSTRUCTION_V3_INDEPENDENT_REVIEW.json','a90b9aff828e845ae38396e5b3a85c6640ff821e47cc1b927aaf74d84056782a','repair_of_previously_rejected_statement'),
 ('AlignedLocalThresholdFamily.v2.lean','ALIGNED_LOCAL_THRESHOLD_FAMILY_V2_INDEPENDENT_REVIEW.json','6dc02ecdc5efac6a64d1c1b337cea24fb0eeab16793bdec9082517bf82a1f33a','new_arbitrary_height_local_statement'),
 ('BalancedSemiprimeWindow.v1.lean','BALANCED_SEMIPRIME_WINDOW_V1_INDEPENDENT_REVIEW.json','2dc976b3daa657f0fea8b00b6975d1f50ddcde177f8feeffbb7c4fb968f1f665','new_conditional_full_window_statement')]
assert len(req['helpers'])==len(expected)==3
results=[]
total=0
for item,(basename,review_name,assembly_sha,kind) in zip(req['helpers'],expected):
    assert Path(item['source']['path']).name==basename
    assert len(item['declarations'])==1
    assert item['declarations'][0]['name'] not in success_names
    assert (item['source']['sha256'],item['guard']['sha256']) not in success_pairs
    data={}
    for role in ['source','guard']:
        ref=item[role]
        assert ref['commit']==remote['commit']
        filename=Path(ref['path']).name
        entry=tree[filename]
        assert entry['type']=='blob'
        content=remote_text[ref['path']].encode()
        assert content==(BASE/'target-analysis'/filename).read_bytes()
        v.verify_blob(ref,content,entry['mode'],entry['sha'],v.MAX_SOURCE_BYTES if role=='source' else v.MAX_GUARD_BYTES)
        assert len(content)==entry['size']
        total+=len(content)
        data[role]=content
    assembled,audit=v.assembled_bytes(item,data['source'],data['guard'])
    assert sha(assembled)==assembly_sha
    assert audit.count(b'#print axioms')==2
    results.append({'id':item['id'],'kind':kind,'source':item['source'],'guard':item['guard'],'source_bytes':len(data['source']),'guard_bytes':len(data['guard']),'mode':'100644','declarations':item['declarations'],'assembled_sha256':sha(assembled),'required_actual_reports':2,'independent_source_review':info(BASE/'target-analysis'/review_name)})
assert total==50284 and total<=v.MAX_BATCH_BYTES
report={
 'schema_version':1,'reviewer':'/root/github_status','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),
 'status':'PASS_immutable_request_binding_offline_only_actual_run_pending',
 'repository':'tharunekam/open-math-agents','request':info(OUT/'request.json'),'verification_key':key,
 'source_commit':remote['commit'],'source_tree':remote['tree']['sha'],'remote_inputs':info(OUT/'INDEPENDENT_REMOTE_INPUTS.json'),
 'adapter':info(adapter),'source_guard_bytes_independently_fetched':True,'regular_immutable_blobs_verified':True,
 'helper_count':3,'selected_source_statements':3,'required_actual_axiom_reports':6,'input_bytes':total,'helpers':results,
 'deduplication':{'previous_successful_inputs_requeued':False,'previous_successful_selected_names_requeued':False,'successful_run1_helpers_excluded':sorted(success_ids),'repaired_alignment_is_previously_rejected':True,'copied_dependency_declarations_not_selected':True,'standalone_SemiprimeCarry_not_selected':True},
 'scope':'One repair of a rejected selected theorem, one arbitrary-height local family and one conditional whole-window criterion. No full R4 existence or catalog acceptance is asserted.',
 'dispatch_boundary':'Parent may publish one request-only permitted-path commit on the actively owned branch. Actual runtime output and all six source-and-guard axiom reports remain necessary.',
 'compiler_invoked':False,'new_workflow_commit_or_run_invented':False,'github_mutations_by_reviewer':False
}
(OUT/'INDEPENDENT_BINDING_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'request_sha256':sha(raw),'verification_key':key,'input_bytes':total,'reports_required':6,'review':info(OUT/'INDEPENDENT_BINDING_REVIEW.json')},indent=2))
