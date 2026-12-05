import argparse,json,subprocess
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
from free_index_congruence import solve
base=Path(__file__).resolve().parent
def run(task):
    r,h=task;n,i,j,M=(r[k] for k in ['n','i','j','period']);z=solve(n,i,j)
    tag=f'all-index-{h}-{n}-{i}-{j}';args=[n,*z['ab'],z['period'],M,12000,h,*z['residues']]
    with (base/(tag+'.hits')).open('w') as out,(base/(tag+'.log')).open('w') as log:
        subprocess.run([str(base/'pell-index-masks'),*map(str,args)],stdout=out,stderr=log,check=True)
    kept=[int(v.split()[0]) for v in (base/(tag+'.hits')).read_text().splitlines()]
    return dict(n=n,i=i,j=j,M=M,heights=kept)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('height',type=int);p.add_argument('src',type=Path);a=p.parse_args()
    rows=[r for r in map(json.loads,a.src.open()) if r['i']!=1]
    with ThreadPoolExecutor(max_workers=2) as ex:
        for x in as_completed([ex.submit(run,(r,a.height)) for r in rows]):print(json.dumps(x.result(),separators=(',',':')),flush=True)
