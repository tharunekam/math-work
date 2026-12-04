"""Bind width-four chart outputs, independent checks, and earlier pinned dependencies."""
import gzip,hashlib,json
from pathlib import Path
D=Path(__file__).resolve().parent
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def j(p):return json.loads(p.read_bytes())
files=sorted(D.glob('section_*.json.gz'))
rows={r['section']:r for r in (json.loads(gzip.decompress(p.read_bytes()))for p in files)}
required={f'{a},{b},{k}:{i}'for a in range(-3,4) for b in range(-3,4) for k in range(1,5) if abs(a)+abs(b)+k==4 for i in range(4)}
assert set(rows)==required and all(r['classification']=='complete_global_finite_bound' and r['height']['resolved'] for r in rows.values())
audit=j(D/'audit-group-0-25.json');mod=j(D/'audit-modular-resultants.json')
assert set(audit['records'])==set(mod['records'])==required
pairs=sum(r['distinct_checked_chart_specializations']for r in rows.values())
assert pairs==sum(r['independent_checked_specializations']for r in audit['records'].values())
assert all(not r['positive_integer_outputs'] and not r['poles'] for r in rows.values())
lim=max(int(r['height']['denominator_height_bound'])for r in rows.values())
dependencies=['sadowski-symbolic/'+s for s in ['norm_sections.py','conic_sections.py','conic_height.py','conic-sections.json']]
dependencies+=['sadowski-symbolic-independent/'+s for s in ['conic_review.py','conic-bound.md','conic-audit.md','conic-receipt.json']]
dependencies+=['checkpoint-residue/elliptic-search/cf_residue.py']
checks=['check_shell.py','audit_shell.py','modular_resultants.py','summarize.py','control.log','chunk-1.log','chunk-2.log','audit-group-0-25.json','audit-modular-resultants.json','optional-symbolic-status.json','README.md']
bound_degrees=[r['height']['remaining_homogeneous_degree'] for r in rows.values()]
out={'target':'mo-511399','family':'a=1,b=12t+7,c=12t²+19t+8, integer t>=1, both signs s²=33t²+46t+17',
     'section_scope':'All |m|+|n|+k=4 with k>0 and four translates by rational 2-torsion. The fixed y signs are recorded in check_shell.py.',
     'vectors':25,'charts':100,'unresolved_charts':0,'positive_integer_outputs':0,'poles_in_checked_specializations':0,
     'remaining_homogeneous_degree_range':[min(bound_degrees),max(bound_degrees)],'maximum_denominator_bound':str(lim),'maximum_denominator_bound_bits':lim.bit_length(),
     'maximum_bound_primitive_signed_slopes':audit['primitive_slopes_at_global_bound'],'maximum_bound_signed_integral_parameters':audit['original_integral_parameters_at_global_bound'],
     'finite_integral_chart_specializations':sum(r['finite_integral_slope_count']for r in rows.values()),
     'distinct_chart_specializations_rechecked_by_direct_group_law':pairs,'independently_verified_absolute_resultants':2*len(mod['records']),
     'modular_residue_checks':sum(e[0] for z in mod['records'].values() for e in z),'compressed_chart_total_bytes':sum(p.stat().st_size for p in files),
     'historical_polynomial_pair_controls':['-1,0,2:0','0,0,3:3','1,1,1:0','-2,0,1:3'],
     'input_sha256':{s:h(D.parent/s) for s in dependencies},'local_source_and_evidence_sha256':{s:h(D/s) for s in checks},
     'chart_sha256':{p.name:h(p) for p in files},'original_existence_problem_solved':False}
p=D/'width4-receipt.json';p.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n');print(p.name,h(p))
