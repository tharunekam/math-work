"""Assemble the direct fully replayed C++ proof, with explicit public tape hashes, for all 83 original marks."""
import hashlib,json,time
from pathlib import Path
p=Path(__file__).resolve().parent;b=p.parent;old=b/'verified-15766'
def get(f):return json.loads(f.read_bytes())
h891=get(b/'normal-891/complete-normal-891.json')
early=get(old/'coverage-after-17.json')['all_certified_group45_cases']
h1455=get(old/'normal-1455-complete.json')['case_receipts']
orig=get(p/'checked-83.json')['complete_eligible_row_ids']
sets=[sorted(r['id'] for r in early),sorted(r['id'] for r in h1455),h891['all_23_roots'],h891['remaining_group45_original_marks']]
assert [len(s) for s in sets]==[17,2,23,41] and sorted(n for s in sets for n in s)==orig
proofs=[];refs={}
for host,tag in [(112844,'112844'),(111334,'111334'),(1205,'1205-cpp'),(1208,'1208-cpp')]:
    r=get(p/f'public-readback-{tag}.json');refs[host]=r['pin']
    for i,n in r['preorders_rebuilt'].items():
        c=get(p/i/'proof.json');assert c['size']==n and c['cpp_exit']==0 and not c['open'] and c['second_host']==host
        proofs.append({'id':int(i),'signed_D281_values':c['signed_D281_values'],'raw_preorder_sha256':c['raw_sha256'],'public_commit':r['pin'],**c['direct_cpp_replay']})
assert sorted(x['id'] for x in proofs)==sets[-1]
nodes=sum(x['nodes'] for x in proofs);dead=sum(x['empty_groups'] for x in proofs);signed=sum(x['leaves_with_unsigned_candidate'] for x in proofs)
assert (nodes,dead,signed)==(33383023,17955133,1654208)
d={'scope':'bare rooted specimen 323, all regular translation extensions satisfying the specimen line and plane hypotheses',
    'incompatible_signed_families':[[[112,1637],[889,261]],[[112,1637],[255,1357]],[[112,1637],[255,1895]]],
    'reciprocity':'Each listed pair is a forbidden conjunction. Both members are signed hypotheses.',
    'all_83_original_ids':orig,'original_partition_sizes':[len(s) for s in sets],'four_disjoint_mark_id_sets':sets,
    'input_original_frontier_1173':3703,'new_root_count':len(proofs),'unresolved_original_marks':[],
    'complete_dfs_nodes':nodes+h891['cumulative_dfs_decisions'],'complete_empty_domains':dead+h891['cumulative_dead_mandatory_groups'],
    'new_dfs_nodes':nodes,'new_empty_domains':dead,'new_signed_only_terminal_domains':signed,'host_archive_commits':refs,
    'prior_42_mark_master':'c51bbc826a288b0fac23a2fa4b17c3e1810bc488','prior17_proof':'e37992636604a8257d7d63fd25ad08e0a8116210','prior_two_normal1455':'b2ac2799ba8734e98569fcec4f201a509f81c1bd',
    'bare_native_trigger_check':get(p/'checked-triggers.json'),'original_coordinate_partition':get(p/'checked-83.json'),
    'all_new_cpp_case_replays':sorted(proofs,key=lambda r:r['id']),
    'verification':'Every new complete preorder independently replayed in C++ against three SHA-256-pinned physical/signed input files. Every published chunk was redownloaded from an empty Git object database and reassembled. Additional stock JavaScript and resume-boundary checks are recorded separately.',
    'qualified_primitive_cells':{'D112=1637':[[d,v] for v,arms in [(261,[889,1123,1357]),(1357,[255,874,1129]),(1895,[255,874,1129])] for d in arms],'D889=261':[[d,1637] for d in [112,801,944]]}}
assert d['complete_dfs_nodes']==65775683 and d['complete_empty_domains']==35329966
(p/'signed-obstruction-first-complete.json').write_text(json.dumps(d,indent=2)+'\n')
files=['signed-obstruction-first-complete.json','first-complete.py','check-triggers.py','checked-triggers.json','check-original-83.mjs','checked-83.json','negative-controls.py','negative-control-results.json','NativeD889Exclusion.lean','ReimportNativeD889Exclusion.lean','kernel-compile.log','kernel-reimport.log','trigger-original-calculation.log']
files+=['public-readback-'+x+'.json' for x in ['112844','111334','1205-cpp','1208-cpp']]
stage={'host':'first-complete','files':{}}
for f in files:
 data=(p/f).read_bytes();assert data
 stage['files'][f]={'source':f,'bytes':len(data),'sha':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()}
(p/'stage-first-complete.json').write_text(json.dumps(stage)+'\n')
print('all83 CPP and immutable physical tape reassembly',d['complete_dfs_nodes'],d['complete_empty_domains'])
