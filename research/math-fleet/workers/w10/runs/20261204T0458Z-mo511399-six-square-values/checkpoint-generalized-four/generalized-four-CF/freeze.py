"""Freeze the completed input list and all per-squareclass results in two compact archives."""
from pathlib import Path
from collections import Counter
import gzip,hashlib,json,shutil
here=Path(__file__).resolve().parent
base=here.parent
frozen=base/'checkpoint-generalized-four'
def jwrite(path,obj):path.write_text(json.dumps(obj,indent=2)+'\n')
def gzwrite(path,obj):path.write_bytes(gzip.compress(json.dumps(obj,separators=(',',':')).encode(),compresslevel=9,mtime=0))
def copy(src,rel):
    q=frozen/rel;q.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(src,q)
models=json.load(gzip.open(here/'projected.json.gz'))
done=[json.loads(q.read_text())for q in sorted((here/'results').glob('*.json'))]
assert len(models)==len(done)==198 and all(r['status']=='complete' for r in done)
assert {r['index'] for r in models}=={r['index']for r in done}
summary={'source_count':200,'excluded_prior_complete':json.loads((here/'plan.json').read_text())['excluded'],
         'completed':len(done),'bound':'10^120 (inclusive, in original positive-integer x)',
         'witness_count_histogram':dict(Counter(len(r['all_x']) for r in done)),
         'new':[(r['index'],r['new']) for r in done if r['new']],
         'totals':{k:sum(r[k]for r in done)for k in ['raw_k_count','after_projection','after_local','convergent_streams','convergent_terms','pell_solutions']},
         'maximum_single_model_convergent_streams':max(r['convergent_streams']for r in done),
         'per_curve_stream_cap':100000,'aggregate_stream_cap':1000000,'budget_skips':[],
         'algorithm_review_sha256_manifest':'46d8aaf11365ed973d8cb766374c2a0b7c89fba7cc58ecadcec538aa74d31807'}
jwrite(here/'summary.json',summary)
gzwrite(here/'all-results.json.gz',done)
for n in ('projected.json.gz','plan.json','all-results.json.gz','summary.json','plan.py','execute.py','controls.py','direct-controls.json','review.md','freeze.py'):
    copy(here/n,Path('generalized-four-CF')/n)
for n in ('projected.py','fast_residue.py','scan.py','primality.py','native_driver.py','stream_cf.cpp'):
    copy(base/'pell-specializations'/n,Path('pell-specializations')/n)
for n in ('family60-distinct-input.tsv','cf_hybrid.py','cf_partial.py','cf_pell.py','cf_residue.py','fixed_pell.py','pell_ec.py'):
    copy(base/'elliptic-search'/n,Path('elliptic-search')/n)
copy(base/'last-five-curve'/'local_descent.py',Path('last-five-curve')/'local_descent.py')
for n in ('general_family.py','family60-10k.log'):
    copy(base/'independent-route'/n,Path('independent-route')/n)
files=sorted(q for q in frozen.rglob('*') if q.is_file() and q.name!='SHA256SUMS')
manifest=''.join(hashlib.sha256(q.read_bytes()).hexdigest()+'  '+str(q.relative_to(frozen))+'\n'for q in files)
(frozen/'SHA256SUMS').write_text(manifest)
print(len(files),sum(q.stat().st_size for q in files),hashlib.sha256(manifest.encode()).hexdigest())
