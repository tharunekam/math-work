"""Bind observed root process outputs to the frozen verifier files."""
import hashlib,json
from pathlib import Path
base=Path(__file__).resolve().parents[1]
observed=json.loads((base/'review/thirteen_forest_observed_runs.json').read_text())
for row in observed['runs']:
    assert row['exit_code']==0,row['name']
    reference=(base/row['reference']).read_text()
    row['reference_output_matched']=row['stdout']==reference
    assert row['reference_output_matched'],row['name']
    row['source_sha256']=hashlib.sha256((base/row['source']).read_bytes()).hexdigest()
    row['reference_sha256']=hashlib.sha256((base/row['reference']).read_bytes()).hexdigest()
dependencies=[
 'matching_rigidity/thirteen_leaf_orders.md','matching_rigidity/thirteen_leaf_ternary.py',
 'matching_rigidity/thirteen_rank_four.md','matching_rigidity/thirteen_two_pins.py',
 'matching_rigidity/thirteen_forest_only.md','concurrent_review/thirteen_leaf_orders_audit.md',
 'concurrent_review/thirteen_forest_only_audit.md','review/thirteen_forest_root_review.md']
observed['additional_source_sha256']={p:hashlib.sha256((base/p).read_bytes()).hexdigest() for p in dependencies}
observed.update(all_outputs_matched=True,ordinary_cyclic_exclusion_checked=True,
                full_eighteen_site_case_solved=False,whole_problem_solved=False,
                original_target_lean_checked=False)
target=base/'review/thirteen_forest_root_replay.json'
target.write_text(json.dumps(observed,indent=2)+'\n')
print(json.dumps({'receipt':str(target),'sha256':hashlib.sha256(target.read_bytes()).hexdigest(),
                  'all_outputs_matched':True,'runs':len(observed['runs'])}))
