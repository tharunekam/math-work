#!/usr/bin/env python3
"""Independent exact-source regional architecture review; no Lean execution."""
import collections
import contextlib
import hashlib
import io
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
WORK = HERE.parent
PEER = WORK / 'four-region-architecture-b3e8'
SESSION = 'sess-20261214-0606-b3e8'
PINS = {'analyze.py':'1e92c3276404989f4ca0481f9546763464e35f3e',
        'report.json':'5f9d4865459a5d1859fad193a760671360207dc0',
        'FourRegionProposal.lean':'938601d1ebea5d0f0b32ebe3fc61831cb7db78e6',
        'all922-obligations.json':'89466b2125b3ad8d2f8399dc80ff8d79bf89a8b9',
        'reproduction-bindings.json':'4063f78f9f6711e1616be98cfca9c677d6b53f61'}

def meta(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def bound(b,r):
    a=meta(b)
    for key in ['bytes','sha256','git_blob']:
        if key in r: assert a[key]==r[key],(key,a[key],r[key])

raw={name:(PEER/name).read_bytes() for name in PINS}
for name,b in raw.items():assert meta(b)['git_blob']==PINS[name]
report=json.loads(raw['report.json'])
assert report['status']=='SOURCE_BOUND_MATHEMATICAL_PARTITION_AND_PROVISIONAL_BUDGETS_ONLY'
assert report['cuts']==[6997,11689,19157]
assert report['full_H3_proof'] is False and report['stock_verdict'] is None
assert report['new_Lean_execution'] is False and report['row_computations']==report['new_row_claims']==0
assert report['Git_refs_changed'] is False and report['upstream_mutations'] is False
for r in json.loads(raw['reproduction-bindings.json'])['inputs']:bound((ROOT/r['path']).read_bytes(),r)
for r in report['primary_checker_sources']:
    assert r['repository']=='lefttosolve2/open-math-agents'
    assert r['commit']=='a653a93906d8612b611075901b2e0463c0015b3a'
    bound((PEER/'inputs'/r['local_name']).read_bytes(),r)

# The target is restated literally, with only a predicate over its own bound w
# inserted. No reference to an assumed full H3 is smuggled into a child.
parent_b=(ROOT/report['canonical_parent']['path']).read_bytes()
assert meta(parent_b)['git_blob']=='462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a'
parent=parent_b.decode()
body=parent.split('def H3 : Prop := ',1)[1].split('\n\n/-- Bound the binary exponent for the surviving even exponents and large Fermat primes. -/',1)[0]
head='∀ n w z s : ℕ, '
assert body.startswith(head)
proposal=raw['FourRegionProposal.lean'].decode()
target=report['canonical_import_and_target']['target']
assert target=='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3'
predicates=['w ≤ 6997','6997 < w ∧ w ≤ 11689','11689 < w ∧ w ≤ 19157','19157 < w']
children=re.findall(r'(?ms)^def H([1-4]) : Prop := (.*?)(?=\n\n(?:def|theorem))',proposal)
assert len(children)==4
for (number,child),predicate,region in zip(children,predicates,report['regions']):
    expected=head+'('+predicate+') → '+body[len(head):]
    assert child==expected and int(number)==region['region']
    assert len(child)==region['inline_H_body_characters']<2000
    assert len(child.encode())==region['inline_H_body_bytes']
    assert target not in child and 'type_of%' not in child and not re.search(r'\bH[1-4]\b',child)
assert re.findall(r'^def (\w+)',proposal,re.M)==['H1','H2','H3','H4']
assert f'theorem main : H1 → H2 → H3 → H4 → {target} := by' in proposal
assert proposal.count('inputs lo large residue binary multiple height divisor')==5
assert 'by_cases a : w ≤ 6997' in proposal and 'by_cases b : w ≤ 11689' in proposal and 'by_cases c : w ≤ 19157' in proposal
assert 'h1 n w z s a inputs' in proposal
assert 'h2 n w z s ⟨by omega, b⟩ inputs' in proposal
assert 'h3 n w z s ⟨by omega, c⟩ inputs' in proposal
assert 'h4 n w z s (by omega) inputs' in proposal
# Every possible ordering interval, all endpoints, and outside-original-range
# values match exactly one child. General exhaustiveness is the ordinary total
# order law on Nat, used by the three explicit cases above.
def region_of(w):return 1 if w<=6997 else 2 if w<=11689 else 3 if w<=19157 else 4
for w in [0,2625,2633,6996,6997,6998,11688,11689,11690,19156,19157,19158,24989,24990,10**50]:
    flags=[w<=6997,6997<w<=11689,11689<w<=19157,19157<w]
    assert sum(flags)==1 and flags[region_of(w)-1]

# Compare every mode/index/base/certificate to the independently pinned literal
# core, not just to the analysis' coverage snapshot or its proposed partition.
core_b=(ROOT/'h3-inputs/PureNumericDefault.lean').read_bytes()
assert meta(core_b)['git_blob']=='900aa63f3c5c4f730f6bd0cf57e7bcab624fd965'
core=core_b.decode()
original={}
for mode,row_name,table_names in [('ordinary','ordinaryRows',[f'ordinary{i}' for i in range(22)]),('sixHoles','sixHoleRows',['sixHoles0','sixHoles1'])]:
    rows=[int(x.strip()) for x in re.search(r'def '+row_name+r' : List Nat := \[([^\]]*)\]',core)[1].split(',')]
    certificates=[]
    for name in table_names:
        certificates+=re.findall(r'0x[0-9a-f]+',re.search(r'def '+name+r' : List Nat := \[([^\]]*)\]',core)[1])
    assert len(rows)==len(certificates)==(849 if mode=='ordinary' else 73)
    for i,(w,cert) in enumerate(zip(rows,certificates)):original[(mode,i)]={'base':w,'certificate':cert}
coverage=json.loads((ROOT/report['input_coverage']['path']).read_bytes())
inventory=json.loads(raw['all922-obligations.json'])
assert len(inventory)==len(coverage['rows'])==len(original)==922
assert len({r['base'] for r in inventory})==922
covered={(r['mode'],r['original_index']):r for r in coverage['rows']}
indexed={(r['mode'],r['original_index']):r for r in inventory}
assert set(covered)==set(indexed)==set(original)
prefix_b=(ROOT/report['candidate_prefix']['path']).read_bytes()
assert meta(prefix_b)['git_blob']=='65aad54fb775472b5aa1b0f8918bfb7a9ed43c28'
prefix=prefix_b.decode()
expressions={'ordinary':[],'sixHoles':[]}
for name,body_text in re.findall(r'(?m)^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]',prefix):
    expressions['ordinary' if name.startswith('ordinary') else 'sixHoles']+=body_text.split(',')
dictionary=int(re.findall(r'let z := \((0x[0-9a-f]+) >>>',prefix)[0],16)
entries=[]
for i in range(512):
    word=(dictionary//2**(36*i))%2**36
    width,value=word%16,word//16
    assert 1<=width<=8 and value<16**width
    entries.append(format(value,'0'+str(width)+'x'))
old_failures=set(json.loads((ROOT/report['input_historical_failures']['path']).read_bytes())['remaining_indices'])
assert len(old_failures)==175
for key,orig in original.items():
    row,entry=covered[key],indexed[key]
    assert row['base']==entry['base']==orig['base'] and row['certificate']==orig['certificate']
    assert entry['packet_index']==row.get('packet_index')
    assert entry['certificate_sha256']==meta(orig['certificate'].encode())['sha256']
    expression=expressions[key[0]][key[1]]
    assert entry['expression_sha256']==meta(expression.encode())['sha256']
    assert re.fullmatch(r'd 0x[0-9a-f]+',expression)
    code,pieces=int(expression[2:],16),[]
    while code>1:
        token,code=code%512,code//512
        pieces.append(entries[token])
    assert code==1 and int(''.join(reversed(pieces)),16)==int(orig['certificate'],16)
    word,count=int(orig['certificate'],16)>>7,0
    while word:
        word>>=1 if word&1 else 2
        count+=1
    assert entry['encoded_actions']==count
    assert entry['historically_failed']==(row.get('packet_index') in old_failures)
    assert entry['region']==region_of(orig['base'])
assert sum(r['accepted'] for r in covered.values())==748
assert all(not r['accepted'] for r in covered.values() if r.get('packet_index') in {680,688,689,706,708,719,724})
assert report['completion_inventory_scope']['known_authenticated_lower_bound']==748+7
assert report['completion_inventory_scope']['this_is_not_current_global_coverage_or_an_unproved_count']
weighted=sorted(inventory,key=lambda r:r['base'])
total=sum(r['encoded_actions'] for r in weighted if r['historically_failed'])
cuts=[];accumulated=0
for r in weighted:
    accumulated+=r['encoded_actions'] if r['historically_failed'] else 0
    if len(cuts)<3 and 4*accumulated>=total*(len(cuts)+1):cuts.append(r['base'])
assert cuts==[6997,11689,19157]
regional_counts=[]
for r in report['regions']:
    selected=[x for x in inventory if x['region']==r['region']]
    counts=collections.Counter(x['mode'] for x in selected)
    assert r['ordinary_obligations']==counts['ordinary'] and r['six_hole_obligations']==counts['sixHoles']
    assert r['total_original_obligations']==len(selected)
    assert r['original_bases']==sorted(x['base'] for x in selected)
    assert r['historical175_failure_members']==sum(x['historically_failed'] for x in selected)
    assert r['historically_failed_encoded_actions']==sum(x['encoded_actions'] for x in selected if x['historically_failed'])
    assert r['runtime_model_is_not_a_bound_or_a_gate_prediction']
    regional_counts.append({'region':r['region'],'ordinary':counts['ordinary'],'sixHoles':counts['sixHoles'],'total':len(selected)})
assert [r['total'] for r in regional_counts]==[168,182,319,253]
for model in report['further_exhaustive_interval_models']:
    assert model['runtime_is_not_a_bound_or_gate_prediction'] and model['reduction_files_created_or_published']==0
    spans=model['interval_original_obligation_spans']
    assert len(spans)==4**model['depth']==model['terminal_intervals']
    combined=[]
    for lower,upper,count in spans:
        selected=[r['base'] for r in inventory if lower<=r['base']<=upper]
        assert len(selected)==count and min(selected)==lower and max(selected)==upper
        combined+=selected
    assert sorted(combined)==sorted(r['base'] for r in inventory)

# Independently reconstruct the exact byte subtraction and every regional data
# list. The removed block has not been claimed safe or written as a candidate.
start='section\nnamespace WitegNumericInstructions\nopen WitegForest WitegRejectedCover\nopen E1052H3B3e8.NumericPacking\n'
end='section\nnamespace WitegRejectedCover\nopen WitegForest\ntheorem registered_premise_of_rows'
a,b=prefix.index(start),prefix.index(end)
removed=prefix[a:b]
diagnostic='#print axioms WitegNumericInstructions.finish\n'
remainder=(prefix[:a]+prefix[b:]).replace(diagnostic,'')
assert len(removed.encode())==149310 and len(diagnostic.encode())==46 and len(remainder.encode())==309361
components=report['size_components']
assert components['table_omission_not_yet_dependency_or_Lean_verified'] and components['no_edited_pruned_Lean_leaf_was_written']
assert components['hypothetical_prefix_without_that_block_bytes']==309361
flat=lambda s:re.sub(r'(?m)^import [^\n]*\n','',s)
bridge_b=(WORK/'region-bridge-b3e8/lemmas/E1052SessionB3e8/RegionBridge.lean').read_bytes()
assert meta(bridge_b)['git_blob']=='610f58cae0e82af432fadf4b4262845656d07f88'
bridge_flat=len(flat(bridge_b.decode()).encode())
shared_flat=sum(len(flat((WORK/'block-proof-b3e8/project-02'/p).read_bytes().decode()).encode()) for p in ['lemmas/H3ResidualF2f3/Composition.lean','lemmas/H3SegmentedF2f3/Adapter.lean'])
assert bridge_flat==7093 and shared_flat==14051
for r in report['regions']:
    selected=sorted([x for x in inventory if x['region']==r['region']],key=lambda x:x['base'])
    data='namespace E1052SessionB3e8.RegionData'+str(r['region'])+'\nopen E1052H3B3e8.NumericPacking\n'
    for mode in ['ordinary','sixHoles']:
        members=[x for x in selected if x['mode']==mode]
        data+='def '+mode+'Bases : List Nat := ['+','.join(str(x['base']) for x in members)+']\n'
        data+='def '+mode+'Certs : List Nat := ['+','.join(expressions[mode][x['original_index']] for x in members)+']\n'
    data+='end E1052SessionB3e8.RegionData'+str(r['region'])+'\n'
    assert len(data.encode())==r['regional_data_definition_bytes']
    total_bytes=309361+bridge_flat+shared_flat+len(data.encode())
    assert total_bytes==r['provisional_common_bridge_data_and_shared_helpers_bytes']
    assert 524288-total_bytes==r['provisional_remaining_512KiB_bytes']
    assert r['that_analogy_excludes_all_cursor_data_and_other_rows']

# Check the source-pinned standard cap and exact target exception list. These
# rules constrain a future stock submission, not the research artifact verdict.
lint=(PEER/'inputs/tools_lint.py').read_bytes().decode()
assert 'cap_kib = 512' in lint and 'if len(raw) > cap_kib * 1024:' in lint
assert 'if not 2 <= k <= 4' in lint and 'if len(txt) > 2000:' in lint
large=(HERE/'upstream-large-proofs.txt').read_bytes()
exceptions=[line.split('#',1)[0].split() for line in large.decode().splitlines() if line.split('#',1)[0].strip()]
assert [x[0] for x in exceptions]==['tarski-finite-basis-semigroups','grid-prime-labeling']
assert all('Erdos1052' not in x[0] for x in exceptions)
assert report['stock_limits']['submission_source_bytes']==524288
check=(PEER/'inputs/tools_check.sh').read_bytes().decode()
assert 'timeout 1200 lake build' in check and 'timeout 1800 lake env lean --json' in check
assert not re.search(r'(?m)^[^#\n]*leanchecker',check)
batch=(PEER/'inputs/tools_batch_check.sh').read_bytes().decode()
assert 'timeout -k 30 3400 bwrap' in batch and 'MemoryMax=$CHECK_MEM' in batch and 'MemorySwapMax=0' in batch
assert 'CHECK_MEM_ALONE:-13G' in batch and 'CHECK_MEM: "6G"' in (PEER/'inputs/.github_workflows_batch-check.yml').read_bytes().decode()
assert 'maxRecDepth.set (maxHeartbeats.set {} 200000) 512' in (PEER/'inputs/tools_oma_guard.lean').read_bytes().decode()

# Execute the reviewed source-only analyzer into this independent output tree.
# Existing proof/checker input files remain read-only and no Lean job is started.
(HERE/'inputs').mkdir(exist_ok=True)
for p in (PEER/'inputs').iterdir():
    if p.is_file():(HERE/'inputs'/p.name).write_bytes(p.read_bytes())
scope={'__name__':'independent_source_analysis_replay','__file__':str(HERE/'analyze.py')}
exec(compile(raw['analyze.py'],'<reviewed source-only regional analyzer>','exec'),scope)
capture=io.StringIO()
with contextlib.redirect_stdout(capture):scope['main']()
(HERE/'analysis-replay.stdout').write_text(capture.getvalue())
assert (HERE/'FourRegionProposal.lean').read_bytes()==raw['FourRegionProposal.lean']
assert (HERE/'all922-obligations.json').read_bytes()==raw['all922-obligations.json']
assert (HERE/'reproduction-bindings.json').read_bytes()==raw['reproduction-bindings.json']
reproduced=json.loads((HERE/'report.json').read_bytes())
def normalize(v):
    if isinstance(v,str):return v.replace('h3-work/four-region-independent-b3e8/','h3-work/four-region-architecture-b3e8/')
    if isinstance(v,list):return [normalize(x) for x in v]
    if isinstance(v,dict):return {k:normalize(x) for k,x in v.items()}
    return v
assert normalize(reproduced)==report
for name,b in raw.items():assert (PEER/name).read_bytes()==b
review={'schema':'e1052-four-region-independent-source-review-v1','session_id':SESSION,'reviewer':'/root/audit_prs',
    'status':'EXACT_MATHEMATICAL_PARTITION_AND_PROVISIONAL_ACCOUNTING_REVIEWED',
    'reviewed_inputs':{name:meta(b) for name,b in raw.items()},'canonical_parent':meta(parent_b),
    'four_original_inline_H3_bodies_unchanged_except_bound_w_interval':True,
    'exhaustive_disjoint_cutpoints':[6997,11689,19157],'exact_original_obligations':922,
    'original_mode_counts':{'ordinary':849,'sixHoles':73},'regional_counts':regional_counts,
    'all_original_mode_index_base_certificate_values_reconciled':True,
    'all_packed_values_independently_decoded':922,'nested_4_16_64_inventory_partitions_complete':True,
    'complete_source_only_analyzer_reproduction_passed':True,
    'hypothetical_table_omission_bytes':149356,'hypothetical_remaining_prefix_bytes':309361,
    'no_safety_of_table_omission_or_runtime_fit_inferred':True,
    'target_has_no_large_proof_exception_at_checker_pin':True,
    'large_proof_exception_source':{'repository':'lefttosolve2/open-math-agents','commit':'a653a93906d8612b611075901b2e0463c0015b3a','path':'tools/large_proofs.txt',**meta(large)},
    'own_newly_verified_filtered_helper_index':'435846240ef6ebc2f4c09834d401163a682d98a8',
    'new_Lean_jobs':0,'ref_writes':0,'concrete_row_closures_supplied':0,'full_H3_proof':False,'stock_verdict':None,
    'limitations':['The illustrative R1 namespace is unreserved; no reduction was submitted or kernel-checked by this review.',
                   'The budgeted table omission and regional data integration are unproved source arithmetic.',
                   'The 175-failure weighting is a historical sample; the completion numbers are not a refreshed global audit.',
                   'Linear runtime extrapolations are not bounds, and four top-level intervals need not be four terminal files.']}
(HERE/'independent-review.json').write_text(json.dumps(review,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in review.items() if k not in ['reviewed_inputs','large_proof_exception_source','limitations']},indent=2))
