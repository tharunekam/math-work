"""Bind exact observed root replays to the frozen forest and conductor files."""
from pathlib import Path
import hashlib,json
base=Path(__file__).resolve().parents[1]
r=json.loads((base/'review/forest_and_conductor_observed_runs.json').read_text())
for row in r['runs']:
    assert row['exit_code']==0,row['name']
    row['source_sha256']=hashlib.sha256((base/row['source']).read_bytes()).hexdigest()
    if 'reference' in row:
        p=base/row['reference']
        row['reference_output_matched']=row['stdout']==p.read_text()
        assert row['reference_output_matched'],row['name']
        row['reference_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
    if row['name'].startswith('paired_residue_'):
        v=json.loads(row['stdout'])
        assert (v['p'],v['nonline_thirds'],v['nonlinear_clique_bound']) in [(7,72,12),(5,156,16)]
deps=[
 'matching_rigidity/thirteen_forest_geometry.md','matching_rigidity/thirteen_path_two_angles.md',
 'matching_rigidity/thirteen_no_path.md','matching_rigidity/thirteen_path_words.py',
 'matching_rigidity/thirteen_path_model.py','matching_rigidity/thirteen_path_three.py',
 'global_forcing/cubic_conductor_descent.md','global_forcing/conductor35.md',
 'global_forcing/conductor35_residue.json','global_forcing/conductor35_p5.json',
 'global_forcing/conductor35_cardinality.md','global_forcing/cm_lifted_lines.md',
 'concurrent_review/thirteen_forest_geometry_audit.md','concurrent_review/thirteen_path_audit.md',
 'concurrent_review/cubic_conductor_audit.md','concurrent_review/conductor35_audit.md',
 'concurrent_review/cm_lifted_lines_audit.md',
 'review/forest_path_root_review.md','review/conductor_extensions_root_review.md']
r['additional_source_sha256']={p:hashlib.sha256((base/p).read_bytes()).hexdigest() for p in deps}
r.update(all_reference_outputs_matched=True,all_eight_runs_exit_zero=True,
         n13_connected_path_excluded=True,full_n13_connected_forest_excluded=False,
         whole_problem_solved=False,full_eighteen_site_case_solved=False)
out=base/'review/forest_and_conductor_root_replay.json'
out.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'runs':len(r['runs']),'all_reference_outputs_matched':True,
                  'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}))
