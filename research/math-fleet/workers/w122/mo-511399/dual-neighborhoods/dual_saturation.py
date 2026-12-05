"""Compute and verify generator transitions after PARI finite-prime saturation."""
from fractions import Fraction
from pathlib import Path
import json,math,subprocess,sys
def run(row,bound):
    a,b,c=row["abc"];e=[-a*b,-a*c,-b*c];A=-sum(e);B=e[0]*e[1]+e[1]*e[2]+e[2]*e[0];C=-math.prod(e)
    P='['+','.join('['+','.join(v)+']'for v in row['reduced'])+']'
    s=f'default(realprecision,110);E=ellinit([0,{A},0,{B},{C}]);P={P};W=ellsaturation(E,P,{bound});r=#P;H=ellheightmatrix(E,concat(W,P));M=round(H[1..r,1..r]^(-1)*H[1..r,(r+1)..(2*r)]);print(vector(r,i,Vec(M[i,])));print(abs(matdet(M)));for(j=1,r,T=P[j];for(i=1,r,T=ellsub(E,T,ellmul(E,W[i],M[i,j])));print(T));for(j=1,r,print(W[j][1],"|",W[j][2]));quit;\n'
    z=subprocess.run(['pari-local/gp-2.17','-fq','-s','96000000'],input=s,text=True,capture_output=True,timeout=180)
    if z.returncode or '***'in z.stderr:raise RuntimeError(z.stderr[:250])
    lines=z.stdout.splitlines();M=json.loads(lines[0]);idx=int(lines[1]);r=row['rank']
    tor=[json.loads(t) for t in lines[2:2+r]];basis=[x.split('|')for x in lines[2+r:]]
    assert len(basis)==r and all(t==[0]or (len(t)==2 and t[0]in e and t[1]==0)for t in tor)
    for x,y in basis:
        X,Y=Fraction(x),Fraction(y);assert Y*Y==math.prod(X-z for z in e)
    return dict(abc=row['abc'],rank=r,primeBound=bound,index=idx,transition=M,torsionCorrections=tor,newBasis=basis)
if __name__=='__main__':
    for f in sys.argv[2:]:
        print(json.dumps(run(json.load(open(f)),int(sys.argv[1])),separators=(',',':')),flush=True)
