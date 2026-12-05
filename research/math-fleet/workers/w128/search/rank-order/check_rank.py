"""Check that the order encoding allows an optimum and excludes one more at small lengths."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from rank_sat import encode

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--solver',default='cadical')
    p.add_argument('--bounds',type=Path,default=Path(__file__).parent.parent/'targets.tsv')
    p.add_argument('--through',type=int,default=35)
    args=p.parse_args()
    table=dict(tuple(map(int,row.split())) for row in args.bounds.read_text().splitlines())
    with TemporaryDirectory() as tmp:
        def check(case):
            n,k,code=case
            prior={i:b for i,b in table.items() if i<n}
            formula=encode(n,k,prior)
            dest=Path(tmp)/f'{n}-{k}.cnf'
            formula.write(dest)
            run=subprocess.run([args.solver,'-q','-t','20',dest],stdout=subprocess.PIPE)
            if run.returncode!=code:
                raise RuntimeError(f'length {n}, threshold {k}, expected solver exit {code}, got {run.returncode}')
        checks=[(n,table[n]+d,10 if d==0 else 20) for n in range(4,args.through+1) for d in (0,1)]
        with ThreadPoolExecutor(2) as pool:
            list(pool.map(check,checks))
    print(f'Passed {len(checks)} SAT/UNSAT controls through length {args.through}.')

if __name__=='__main__':
    main()
