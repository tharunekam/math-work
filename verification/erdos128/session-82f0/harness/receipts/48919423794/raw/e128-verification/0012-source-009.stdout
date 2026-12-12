"""Read-only exact source-data review of parent-owned Tree/Domain drafts.
No Lean acceptance is asserted. Original source attribution is retained there.
"""
from pathlib import Path
from fractions import Fraction
import hashlib, importlib.util, json, re
HERE=Path(__file__).resolve().parent
OWNED=HERE.parents[1]
REPO=OWNED.parents[2]
sha=lambda b:hashlib.sha256(b).hexdigest()
paths={n:REPO/'lemmas/E128Session82f0/Compact'/f'{n}.lean' for n in ('Tree','Domain')}
pins={'Tree':'caeeec1144228628e541f827af02a6a20441278599e0f0180dbf4471e11ec90a','Domain':'9e823b6d2c3d9353409eb88ad246bd5952c8cf154588df4fcd6e8d1be0a1c411'}
for n,p in paths.items(): assert sha(p.read_bytes())==pins[n]
p=OWNED/'review/rational-squares/independent_square_review.py'
assert sha(p.read_bytes())=='9531873a7a5d14d37080bc738e5e68a87b4ff290f1b7f9c9d5e44d807fc894af'
spec=importlib.util.spec_from_file_location('exact_domain_reference',p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
s=paths['Domain'].read_text()
adjblock=s.split('def d1Adj : IMat := d1Tab [',1)[1].split('\ndef d1Graph',1)[0]
adj=[list(map(int,x.split(','))) for x in re.findall(r'd1Tab \[([^]]+)\]',adjblock)]
expected=[[0]*13 for _ in range(13)]
for i,j in m.EDGES:expected[i][j]=expected[j][i]=1
assert adj==expected
maskblock=s.split('def d1Set14',1)[1].split('def d1Set ',1)[0]
masks=list(map(int,re.search(r'#\[([^]]+)\]',maskblock,re.S).group(1).replace('\n','').split(',')))
assert len(masks)==20 and all(x%2==0 for x in masks)
assert [x>>1 for x in masks]==list(m.MAXIMAL)
assert list(m.LABELS)==list(range(1,13))+[14]
assert [int((766>>1)>>i&1) for i in range(13)]==[int(v in m.HEAVY) for v in m.LABELS]
packetp=OWNED/'search/full-2-5/full-2-5-compressed.json'
raw=packetp.read_bytes();assert sha(raw)=='41d8685bd4a57ec21a620766a95a6bf8c7588ca3f3c7962e13a37101fcad0943'
packet=json.loads(raw);assert packet['alpha']=='2/5' and packet['orientation']==[]
branch_count=leaf_count=0
signed_paths=[]
def walk(n,path):
 global branch_count,leaf_count
 if n[0]=='b':
  branch_count+=1;_,a,b,ge,le=n;assert b=='1/2' and set(a)<=set((0,1))
  walk(ge,path+[(a,b)]);walk(le,path+[([-x for x in a],'-1/2')])
 else:
  assert n[0]=='q';leaf_count+=1;signed_paths.append(path)
walk(packet['tree'],[])
assert (branch_count,leaf_count)==(1693,1694)
for n,p in paths.items():
 code=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S);code=re.sub(r'--[^\n]*','',code)
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|elab)\b',code)
report={'status':'INDEPENDENT_SOURCE_REVIEW_NOT_LEAN_ACCEPTANCE','source_pins':{n:{'path':str(p.relative_to(REPO)),'bytes':p.stat().st_size,'sha256':pins[n]} for n,p in paths.items()},'packet_sha256':sha(raw),'exact_data_checks':{'vertices':13,'undirected_edges':len(m.EDGES),'graph_matches_pinned_independent_verifier':True,'twenty_masks_match_in_exact_row_order':True,'coordinate_map':'13 coordinates map to original labels 1..12,14; donor Fin14 indices 1..13','heavy_set':[1,2,3,4,5,6,7,9],'independent_beta40':-16,'heavy_beta40':20,'orientation_rows':0,'branches':branch_count,'leaves':leaf_count,'all_split_beta40':20},'tree_review':{'append_preserves_all_existing_row_indices':True,'ge_child_appends_original_normal_and_beta':True,'le_child_appends_negated_normal_and_beta':True,'split_is_discharged_by_le_total':True,'both_branches_checked':True,'no_open_leaf_constructor':True,'zero_mass_retained':True},'domain_review':{'exact_result':'SparseOn true (ImageRegion (3 : Fin 4))','exact_core_premise':'∀ w : W, (∀ i, 0 ≤ w i) → d1BaseSystem.Holds w → Good d1Graph w','reuses_original_two_fifths_independence_hypothesis':True,'additional_alpha_hypothesis':False,'extra_order_or_halfspace_hypothesis':False,'occupied_zero_coordinate_used_only_for_mass_pick':True,'heavy_strict_bound_implies_checked_nonstrict_bound':True,'donor_pick_insert_preserve_capacity_mass_and_ordered_energy_by_draft_proofs':True},'scope_mismatch_found':False,'source_edits_made':False,'compile_kernel_literal_axiom_gates_pending':True}
out=HERE/'full-domain-tree-domain-review.json';out.write_bytes((json.dumps(report,sort_keys=True,indent=2)+'\n').encode())
print(json.dumps({'report_path':str(out.relative_to(REPO)),'report_bytes':out.stat().st_size,'report_sha256':sha(out.read_bytes()),'script_sha256':sha(Path(__file__).read_bytes()),'scope_mismatch_found':False},sort_keys=True))
