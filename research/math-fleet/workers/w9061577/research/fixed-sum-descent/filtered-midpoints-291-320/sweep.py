from pathlib import Path
import json,subprocess,math,time,sys,hashlib
import local_conditions as lc
from collections import Counter
from subprocess import TimeoutExpired
GP='''default(parisizemax,1500000000);
read("fixed-thue.gp");read("compose.gp");read("export-all.gp");
J=%d;NN=%d;T=6*J;A=-T^2;B=T^3*(24*NN-2*J^3+2*J);
CC=w77AllCoverData(A,B);
for(i=1,#CC,w77Export(CC[i],i));
print("COMPLETE ",#CC);
quit
'''
def do(n,j):
    wf=Path('fibers')/f'{n}_{j}';wf.mkdir(parents=True,exist_ok=True)
    lc.J=j;lc.T=6*j;lc.N=24*n
    gp=GP%(j,n);(wf/'driver.gp').write_text(gp)
    try:
        out=subprocess.run(['gp','-fq'],input=gp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=180).stdout
    except TimeoutExpired:return 'time limit'
    (wf/'descent.log').write_text(out)
    if 'COMPLETE ' not in out or 'at top-level' in out or '***   error' in out:return 'descent unavailable'
    rows=[json.loads(line[5:]) for line in out.splitlines() if line.startswith('DATA ')]
    nrows=int([line.split()[1] for line in out.splitlines() if line.startswith('COMPLETE ')][-1])
    if nrows!=len(rows) or (nrows+1)&nrows or [r[0] for r in rows]!=list(range(1,nrows+1)):raise RuntimeError('missing class')
    (wf/'maps.json').write_text(json.dumps(rows,indent=2)+'\n')
    primes=[(2,12),(3,6)]
    for p in range(5,abs(j)+1,2):
        if j%p==0 and all(p%q for q in range(2,math.isqrt(p)+1)):primes.append((p,2 if p<400 else 1))
    primes += [(p,1) for p in [5,7,11,13,17,19,23,29,31] if all(q!=p for q,k in primes)]
    survivors=[]; traces={}
    for row in rows:
        hist={}
        for p,k in primes:
            counts=lc.run(row,p,k);hist[str(p)]=counts
            if not any(counts[-1]):break
        else:survivors.append(row[0])
        traces[str(row[0])]=hist
    summary={'n':n,'j':j,'nonneutral_classes':len(rows),'survivors':survivors,'traces':traces}
    (wf/'local.json').write_text(json.dumps(summary,indent=2)+'\n')
    if n==45 and j==5 and not survivors:raise RuntimeError('positive known nonneutral control eliminated')
    label='nonneutral locally excluded' if not survivors else 'residual nonneutral classes '+str(survivors)
    print(n,j,len(rows),label,flush=True);return label
def main():
    out=Path('fibers');out.mkdir(exist_ok=True)
    for n,j in [(45,5)]+[(8782,j) for k in (291,293,298,303,304,309,311,317) for j in (k,-k)]:
        result=do(n,j)
        if not (out/f'{n}_{j}'/'local.json').exists():print(n,j,result,flush=True);continue
        if n!=8782:continue
        subprocess.run(['/workspaces/fleet-recovery-dec07/checkpoint.sh','9061577',str((out/f'{n}_{j}').resolve()),f'verification/filtered-midpoints-291-320/{j}',f'OEIS A000330 n=8782: signed midpoint {j} descent, {result}; 0 added sorry'],check=True)
if __name__=='__main__':main()
