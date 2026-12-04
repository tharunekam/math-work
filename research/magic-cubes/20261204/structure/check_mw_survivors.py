"""Independent PARI group law and rational-root audit of the complete survivor TSV."""
import sys,subprocess
from pathlib import Path

source=Path(sys.argv[1]);survivors=Path(sys.argv[2])
gp=Path(__file__).resolve().parents[1]/'elliptic/runtime/usr/bin/gp-2.17'
D={}
for row in source.read_text().splitlines():
    r=row.split();k=int(r[5]);D[r[0]]=(r[1],r[2],r[3],r[4],['['+r[6+2*j]+','+r[7+2*j]+']' for j in range(k)])
code=['''verify(z,a3,b0,scale,shift,pts,ns)={my(E=ellinit([0,0,a3,0,b0]),S=[0],candidates=[],P,Q,F,H,f,X,us,u);for(i=1,#pts,if(!ellisoncurve(E,pts[i]),error("basis point off curve"));S=elladd(E,S,ellmul(E,pts[i],ns[i])));if(#S!=2,error("infinite target"));X=scale^2*S[1]+shift;F=-(17*x^3+129*x^2+69*x+1)*z^3-3*(1-x)^3*z^2+3*(x^2+10*x+7)*(1-x)*z-(1-x)^3;H=deriv(F)^2-(3/2)*F*deriv(F,2);us=nfroots(,X^3*F^2-64*H^3);for(i=1,#us,u=us[i];if(ispower(u,3)&&ispower(subst(F,x,u),3)&&issquare(u*z^2+(u-1)/3),candidates=concat(candidates,[u])));print(z," ",#us," ",candidates);}'''.replace('deriv(F,2)','deriv(deriv(F))')]
for row in survivors.read_text().splitlines():
    z,*ns=row.split();a3,b0,sc,r,pts=D[z]
    code.append('verify('+','.join([z,a3,b0,sc,r,'['+','.join(pts)+']','['+','.join(ns)+']'])+');')
out=subprocess.run([str(gp),'-fq'],input='\n'.join(code)+'\n',capture_output=True,text=True,check=True)
if out.stderr:raise RuntimeError(out.stderr)
rs=out.stdout.strip().splitlines();assert len(rs)==len(code)-1
print(out.stdout,end='')
assert all(r.endswith(' [1]') for r in rs)
print(f'{len(rs)} target points checked; only u=1 lifts.')
