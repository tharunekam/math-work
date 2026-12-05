"""Run the maximal-biclique census, compress its individual attaining masks, and audit them."""
from collections import Counter
from contextlib import ExitStack
import csv
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import argparse

here=Path(__file__).resolve().parent
out=here/'biclique_verified';out.mkdir(exist_ok=True)
source=here.parent/'search/odd-maxima23.tsv'
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--engine',type=Path,help='path to an already compiled biclique_exact.cpp binary')
parser.add_argument('--verify-only', action='store_true', help='verify all three existing output files')
args=parser.parse_args()
if args.engine:
    engine=args.engine.resolve()
else:
    engine=out/'enumerate'
    subprocess.run(['g++','-std=c++20','-O2','-Wall','-Wextra','-Werror',str(here/'biclique_exact.cpp'),'-o',str(engine)],check=True)

if not args.verify_only:
    with ExitStack() as ctx:
        pipes=[]; zipped=[]
        for name in ('optima','residual'):
            path=out/(name+'.tsv.gz'); sink=ctx.enter_context(path.open('wb'))
            z=subprocess.Popen(['gzip','-n','-6','-c'],stdin=subprocess.PIPE,stdout=sink);zipped.append(z)
            pipes.append(z.stdin.fileno())
        run=subprocess.run(['nice','-n','10',str(engine),str(source),*(f'/dev/fd/{p}' for p in pipes)],pass_fds=pipes,stdout=subprocess.PIPE)
        for z in zipped:z.stdin.close()
        assert all(z.wait()==0 for z in zipped);run.check_returncode()
        (out/'summary.tsv').write_bytes(run.stdout)
rows=list(csv.DictReader((out/'summary.tsv').open(),delimiter='\t'))
expected={r[0]:r[1:3] for r in (list(map(int,s.split())) for s in source.read_text().splitlines())}
assert len(expected)==len(rows)==len(set(int(r['even']) for r in rows))==2892
assert set(expected)=={int(r['even']) for r in rows}
by_word={int(r['even']):r for r in rows}; seen={}; totals=Counter();total_masks=0

def spread(v):
    result=0
    while v:
        bit=v&-v;result|=1<<(2*(bit.bit_length()-1));v^=bit
    return result

def free(v,n):
    return not any(v&(v>>d)&(v>>(2*d))&(v>>(3*d)) for d in range(1,(n-1)//3+1))

with gzip.open(out/'optima.tsv.gz','rt') as f:
    for r in csv.DictReader(f,delimiter='\t'):
        e,o=int(r['even']),int(r['odd']);cap=int(by_word[e]['sharp']);known,witness=expected[e]
        assert o.bit_length()<=45 and o.bit_count()==cap==known
        assert free(spread(e)|(spread(o)<<1),90)
        words=seen.setdefault(e,set());assert o not in words;words.add(o);total_masks+=1
for e,(cap,witness) in expected.items():
    r=by_word[e];assert witness in seen[e] and len(seen[e])==int(r['witness_count']);totals[cap]+=1
residual=[]
with gzip.open(out/'residual.tsv.gz','rt') as f:
    for r in csv.DictReader(f,delimiter='\t'):
        e,x,y,u,b,w=map(int,(r[k] for k in ('even','allowed1','allowed3','quarter','sharp','witness')))
        assert u>17 and b==w.bit_count() and b<=int(by_word[e]['sharp'])
        assert w&~(spread(x)|(spread(y)<<1))==0 and free(spread(e)|(spread(w)<<1),90)
        residual.append(r)
assert len(residual)==sum(int(r['above17']) for r in rows)
assert all(int(r['uniform'])>=int(r['quarter'])>=int(r['sharp']) for r in rows)
result={'fibers':len(rows),'maximal_bicliques':sum(int(r['closures']) for r in rows),'uniform_quarter_bounds':dict(sorted(Counter(int(r['uniform']) for r in rows).items())),'exact_quarter_bounds':dict(sorted(Counter(int(r['quarter']) for r in rows).items())),'residual_closures_after_quarter_bound_17':len(residual),'sharp_odd_bounds':dict(sorted(totals.items())),'distinct_attaining_masks_per_fiber_summed':total_masks,'reference':source.name,'all_reference_witnesses_recovered':True,'direct_original_90_point_progression_replay':True,'kernel_checked':False,'engine_sha256':sha256(engine.read_bytes()).hexdigest(),'input_sha256':sha256(source.read_bytes()).hexdigest(),'sources':{p.name:sha256(p.read_bytes()).hexdigest() for p in [here/'QuarterBounds.hpp',here/'biclique_exact.cpp',here/'run_biclique_audit.py']},'outputs':{p.name:sha256(p.read_bytes()).hexdigest() for p in [out/'summary.tsv',out/'optima.tsv.gz',out/'residual.tsv.gz']}}
(out/'audit.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
