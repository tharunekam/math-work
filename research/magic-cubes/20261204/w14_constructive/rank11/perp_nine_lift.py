"""Reconstruct any bounded chart survivor on the transverse Fermat curve."""
from pathlib import Path
from subprocess import run
from ast import literal_eval
h=Path(__file__).resolve().parent
hits=[list(map(int,s.split())) for s in (h/'perp_nine_scan.out').read_text().splitlines()]
if not hits:
 (h/'perp_nine_solutions.log').write_text('');print('no congruence candidates');raise SystemExit
s=(h/'perp_nine_global.gp').read_text().split('{for(k=1,#survivors')[0]
line=next(s0 for s0 in (h/'perp_nine_charts.gp').read_text().splitlines() if s0.startswith('applyrows('))
s=s.replace('form(id)={',line+'\nread("perp_nine_chart_data.gp");\nform(id,tag,vo)={').replace('print("FORM ",[id,vs,cc]);', '''
my(rec=chartdata[id],opts=rec[6],vl=Mat(vector(3,i,rec[5][i]~)),W=matid(3),powers=vector(#opts,i,(tag\\3^(#opts-i))%3));for(i=1,#opts,W=applyrows(W,Mat(opts[i][2][1+powers[i]]),opts[i][1]));
my(g=nfbasistoalg(B,ii*vl*W*vo~),eta=lift(bb*g^3),la=polcoef(eta,2)/polcoef(lift(th),2),rat=eta-la*lift(th));if(poldegree(rat)>0,print("false congruence ",[id,tag,vo]);return());
my(xx=rat/b0,yy=-la/b0,zz=rt*nfeltnorm(B,g),dden=denominator([xx,yy,zz]));xx*=dden;yy*=dden;zz*=dden;my(gg=gcd([xx,yy,zz]));xx/=gg;yy/=gg;zz/=gg;if(zz<0,xx=-xx;yy=-yy;zz=-zz);
if(517319*(xx^3+yy^3)+3*(197864-517319)*xx^2*yy-3*197864*xx*yy^2!=kk*zz^3,error("invalid norm form lift"));
print("SOLUTION ",[1,dd,[1,0,0,0,2,0,0,1,0],MM,197864,517319,xx,yy,zz]);''')
s+='\n'.join('form(%d,%d,[%d,%d,%d]);'%tuple(v) for v in hits)+'\nquit;\n'
(h/'perp_nine_lift.gp').write_text(s)
with (h/'perp_nine_solutions.log').open('w') as f,(h/'perp_nine_lift.err').open('w') as e:run([str(h.parent.parent/'elliptic/runtime/usr/bin/gp'),'-q','-s','600000000','perp_nine_lift.gp'],cwd=h,stdout=f,stderr=e)
