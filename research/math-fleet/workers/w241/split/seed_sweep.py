"""Rank variable permutations for one fixed case by actual stable solver conflicts."""
import argparse,sys,subprocess,json,re,random
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from cases import CASES,TRIPLES,geometric_cnf
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('case',type=int);parser.add_argument('seeds',type=int);parser.add_argument('--jobs',type=int,default=3);opt=parser.parse_args()
geometric_cnf.FIXED+=tuple((*t,b) for t,b in zip(TRIPLES,CASES[opt.case-1]));vs,geom=geometric_cnf.instance()
def solve(seed):
    perm=list(range(1,len(vs)+1));random.Random(seed).shuffle(perm)
    rows=['p cnf '+str(len(vs))+' '+str(len(geom))]
    for _,c in geom:rows.append(' '.join(str(perm[abs(x)-1]*(1 if x>0 else -1)) for x in c)+' 0')
    p=subprocess.run([here.parents[1]/'w125/cadical/build/cadical','--plain','--stabilizeonly','--no-chrono','--no-binary','--lrat','--seed=0'],input='\n'.join(rows)+'\n',text=True,capture_output=True)
    if p.returncode!=20:raise RuntimeError(p.stderr)
    return (int(re.search(r'^c conflicts:\s+(\d+)',p.stdout,re.M)[1]),seed)
with ThreadPoolExecutor(opt.jobs) as pool:
 for v in sorted(pool.map(solve,range(opt.seeds))):print(*v)
