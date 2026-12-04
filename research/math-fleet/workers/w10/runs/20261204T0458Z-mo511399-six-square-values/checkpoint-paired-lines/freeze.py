"""Freeze the compact local two-secants packet, excluding disposable native executables."""
from collections import Counter
from pathlib import Path
import gzip,hashlib,json,shutil
D=Path(__file__).resolve().parent;O=D.parent/'checkpoint-paired-lines'
def dig(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def stats(p):return {k:int(v)for k,v in (s.split('=')for s in p.read_text().split())}
def main():
    O.mkdir(exist_ok=True)
    include=['classification.md','paired-lines.md','polynomial-sections.md','affine-specializations.md','equal_product.cpp','marked_projective.py',
             'polynomial_sections.py','offline_oracles.py','verify_twists.py','twist_collisions.py','lucas_cf.py','rank_controls.py','freeze.py',
             'initial-5m.log','smooth-13-1e12.log','signed-100k.log','offline-oracles.json','rank-controls.json','old-three-sign-checks.json',
             'twist-independent.json','twist-collisions-34-110.json','polynomial-section-result.json','projective-1500-16.json','lucas-cf50.log']
    for f in include:shutil.copyfile(D/f,O/f)
    data=D/'lucas-cf50.jsonl';(O/'lucas-cf50.jsonl.gz').write_bytes(gzip.compress(data.read_bytes(),compresslevel=9,mtime=0))
    records=[json.loads(s)for s in data.read_text().splitlines()]
    assert len({tuple(r['abc'])for r in records})==len(records)==1120
    dist=Counter(len(r['positive'])for r in records);assert dist=={0:913,1:167,2:40}
    deps=[D.parent/'elliptic-search'/f for f in ['cf_hybrid.py','cf_partial.py','cf_pell.py','cf_residue.py','fixed_pell.py','new-complement-cf60/1_36_1225.json','new-complement-cf60/1_148_21609.json']]
    source=D.parent/'checkpoint-polynomial/elliptic-search/polynomial-section-theorem.md';deps.append(source)
    summary={'target':'mo-511399','normalized_positive_six_found':False,'charts_and_search_families_are_restricted':True,
        'two_lines_positive_integer':{'complete_initial':stats(D/'initial-5m.log'),'complete_13smooth_extension':stats(D/'smooth-13-1e12.log')},
        'signed_integer_control':stats(D/'signed-100k.log'),'rational_projective_cases':json.loads((D/'projective-1500-16.json').read_bytes())['counts'],
        'primitive_Vieta_necessary_class':'For three collinear positive integer inputs, k=(A^2-4B)/C is integral. Vieta descent reduces primitive coefficients to (1,1,k+4).',
        'complete_finite_Pell_roster':{'new_curves':len(records),'maximum_positive_input':str(10**50),'fresh_positive_count_histogram':dict(dist),
            'previous_complete_curves':2,'previous_exact_count_three':2,'candidate_three_signs_collinear':False,'all_fresh_squareclasses':sum(r['squareclasses']for r in records),
            'locally_excluded':sum(r['locally_excluded']for r in records),'complete_norm_classes':sum(r['complete_norm_classes']for r in records),'full_jsonl_sha256':dig(data)},
        'specialized_rank_control':'Both previous third inputs are independent of the generic point modulo torsion, as certified by binary Kummer rows.',
        'Vieta_first_family_polynomial_inputs':['-1','0','v-3','(v-4)/4'],'all_positive_affine_non_generic':'Only finitely many positive integer parameters yield a square on each fixed extra positive affine input, by the squarefree-degree classification and Siegel.',
        'independent_polynomial_minor_checks':14,'sampled_affine_input_count':158899,'affine_kernel_oracle_cases':381,
        'source_dependencies_sha256':{str(p.relative_to(D.parent)):dig(p)for p in deps}}
    p=O/'summary.json';p.write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
    tracked=[p for p in sorted(O.iterdir()) if p.is_file() and p.name!='manifest.json']
    p=O/'manifest.json';p.write_text(json.dumps({'target':'mo-511399','files':{x.name:{'bytes':x.stat().st_size,'sha256':dig(x)}for x in tracked}},indent=2,sort_keys=True)+'\n')
    print(len(tracked),sum(f.stat().st_size for f in tracked),dig(p))
if __name__=='__main__':main()
