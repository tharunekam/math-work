"""Find independent rational generators on a specified non-seed Sadowski fiber."""
from pathlib import Path
from math import isqrt
import re,sys,json,subprocess,os,shutil
from fractions import Fraction as F
base=Path(__file__).resolve().parent
gp=os.environ.get('PARI_GP') or shutil.which('gp') or base.parents[1]/'verification/mo-511399/pari-local/gp-2.17'
def solve(n,s,effort,seconds):
    b=12*n+7;c=12*n*n+19*n+8;A=b*c;B=A+b+c;C=1+b+c
    marks=[0,n,4*n+1,(21*n+13-3*s)//2,(21*n+13+3*s)//2,(16*n*n+20*n+5)*(144*n**3+276*n*n+157*n+24)]
    ps=[]
    for x in marks:
        z=(1+x)*(1+b*x)*(1+c*x);y=isqrt(z);assert z==y*y
        ps.append([A*x,A*y])
    program=f'default(parisizemax,250000000);\nE=ellinit([0,{B},0,{A*C},{A*A}]);points={ps};r=ellrank(E,{effort},points);print(r[1]," ",r[2]," ",r[3]);for(i=1,#r[4],print(r[4][i][1]," ",r[4][i][2]));quit();\n'
    proc=subprocess.run([str(gp),'-fq'],input=program,text=True,capture_output=True,timeout=seconds)
    if proc.returncode or not re.fullmatch(r'\d+ \d+ \d+',proc.stdout.splitlines()[0] if proc.stdout else ''):
        raise RuntimeError((proc.returncode,proc.stdout,proc.stderr))
    low,up,sha=map(int,proc.stdout.splitlines()[0].split());pts=[]
    for line in proc.stdout.splitlines()[1:]:
        X,Y=map(F,line.split())
        assert Y**2==X**3+B*X**2+A*C*X+A*A
        pts.append([str(X),str(Y)])
    return dict(t=n,s=s,effort=effort,lower=low,upper=up,cassels_defect=sha,supplied_marks=marks,points=pts,stderr=proc.stderr.strip())
if __name__=='__main__':
    seed,index,effort=map(int,sys.argv[1:4]);n,s=seed,27 if seed==4 else 274
    for _ in range(index):n,s=1057*n+184*s+736,6072*n+1057*s+4232
    r=solve(n,s,effort,140);out=base/f'fiber-{seed}-{index}-{effort}.json'
    out.write_text(json.dumps(r,indent=2)+'\n');print(n,r['lower'],r['upper'],len(r['points']))
