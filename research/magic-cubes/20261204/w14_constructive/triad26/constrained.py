"""Enumerate the order-two local image coset through its index-two overgroup."""
from local_lattice import *
from points import points
def go(r,C):
 d=ds[r];f=h/f'points{r}_160.gp';template=f.read_text()
 J=json.loads((h/f'local{r}.json').read_text());H=Matrix(J['kernel']);w=Matrix(J['coset']);S=hermite_normal_form(H.T.row_join(w));assert abs(S.det())*2==J['order']
 Q=Matrix([[int(t) for t in z.split(',')] for z in (h/f'gram{r}.log').read_text().splitlines()[1].strip('[]').split(';')])
 M=S.T*Q*S
 gm=lambda m:'['+';'.join(','.join(str(x) for x in row) for row in m.tolist())+']'
 gp=root/'elliptic/runtime/usr/bin/gp'
 rr=subprocess.run([str(gp),'-q'],text=True,input='M='+gm(M)+';print(qflllgram(M));quit;\n',capture_output=True,check=True);assert not rr.stderr
 V=Matrix([[int(t) for t in z.split(',')] for z in rr.stdout.strip().strip('[]').split(';')]);T=S*V
 two=2*H.T.inv()*T;assert all(a.q==1 for a in two);chi=next([int(z)%2 for z in vec] for vec in two.tolist() if any(z%2 for z in vec))
 data={'index':int(T.det()),'transform':[[int(x) for x in row] for row in T.tolist()],'parity':chi}
 (h/f'constrained{r}.json').write_text(json.dumps(data)+'\n')
 s=template.replace('H=160;',f'H={C};').replace(' B=vector(',' T='+gm(T)+';Q=T~*Q*T;U=U*T;chi='+repr(chi)+';authorized=0;\n B=vector(').replace('M=qfminim(Q,H*10^6,3000000,2);','M=qfminim(Q,H*10^6,4000000,2);').replace('my(c=Vec(V[,j]),R=','my(c=Vec(V[,j]));if((chi*c~)%2==0,next);authorized++;my(R=').replace('if(r==9 && (valuation(t-1,3)<3),next);if(r==10 && (valuation(t-1,41)<1),next);','if(r==9 && (valuation(t-1,3)<3),error("rank nine coset"));if(r==10 && (valuation(t-1,41)<1),error("rank ten coset"));').replace('[r,H,M[1],pos,good]','[r,H,M[1],authorized,pos,good]')
 p=h/f'constrained{r}_{C}.gp';p.write_text(s)
 out=Path('/dev/shm')/f'w14triadc{r}_{C}.points'
 with out.open('w') as fo,(h/f'constrained{r}_{C}.err').open('w') as e:subprocess.run([str(gp),'-q','-s','1000000000',str(p)],stdout=fo,stderr=e,check=True)
 er=(h/f'constrained{r}_{C}.err').read_text();assert not er,er
 with out.open('rb') as f0:
  f0.seek(-250,2);st=f0.readlines()[-1].decode().strip();assert st.startswith('STATS ');print(st)
if __name__=='__main__':go(int(sys.argv[1]),int(sys.argv[2]))
