from local_lattice import *
def run(Hmax):
 d=ds[7];rank=7;J=json.loads((h/'local7.json').read_text());H=Matrix(J['kernel']);ws=[Matrix(w) for w in J['representatives']];S=hermite_normal_form(H.T.row_join(Matrix.hstack(*ws)))
 def pars(s):return Matrix([[int(t) for t in row.split(',')] for row in s.strip('[]').split(';')])
 gm=lambda m:'['+';'.join(','.join(str(x) for x in row) for row in m.tolist())+']'
 U,Q=map(pars,(h/'gram7.log').read_text().splitlines()[:2]);W=S.T*Q*S;gp=root/'elliptic/runtime/usr/bin/gp'
 z=subprocess.run([str(gp),'-q'],text=True,input=f'print(qflllgram({gm(W)}));quit;\n',capture_output=True,check=True);V=pars(z.stdout.strip());T=S*V
 from math import lcm
 E=H.T.inv()*T;mod=lcm(*(int(x.q) for x in E));Z=mod*E
 sigs=[list(map(lambda x:int(x)%mod,mod*H.T.inv()*w)) for w in ws];assert len(set(tuple(v) for v in sigs))==len(sigs)
 print('rank-seven affine union generated sublattice index',abs(T.det()),'internal modulus',mod,'allowed cosets',len(ws),flush=True)
 temp=(h/'points9_160.gp').read_text();t0=temp.index(' split=');temp=temp[t0:]
 temp=temp.replace(' B=vector(',f' T={gm(T)};Q=T~*Q*T;U=U*T;Z={gm(Z)};mm={mod};allowed=Set({sigs});authorized=0;\n B=vector(').replace('M=qfminim(Q,H*10^6,3000000,2);','M=qfminim(Q,H*10^6,4000000,2);').replace('my(c=Vec(V[,j]),R=','my(c=Vec(V[,j]));if(!setsearch(allowed,Vec((Z*c~)%mm)),next);authorized++;my(R=').replace('if(r==9 && (valuation(t-1,3)<3),next);if(r==10 && (valuation(t-1,41)<1),next);','if(valuation(t+1,2)<3 || valuation(t-1,5)<1 || valuation(t^3-1,37)<1,error("false rank7 coset"));').replace('[r,H,M[1],pos,good]','[r,H,M[1],authorized,pos,good]').replace('vector(31,j,ellmul(E,B[i],j-16))','vector(61,j,ellmul(E,B[i],j-31))').replace('abs(c[i])>15','abs(c[i])>30').replace('small[i+st][16+c[i]]','small[i+st][31+c[i]]')
 pp='['+','.join('['+','.join(str(F(a)) for a in z)+']' for z in json.loads((h/'base7.json').read_text())['ordinary'])+']'
 src=f'D={d};r=7;U={gm(U)};Q={gm(Q)};E=ellinit([0,-432*D^2]);P={pp};H={Hmax};'+temp
 f=h/f'constrained7_{Hmax}.gp';f.write_text(src);out=Path('/dev/shm')/f'w14triadc7_{Hmax}.points'
 with out.open('w') as fo,(h/f'constrained7_{Hmax}.err').open('w') as e:subprocess.run([str(gp),'-q','-s','1000000000',str(f)],stdout=fo,stderr=e,check=True)
 er=(h/f'constrained7_{Hmax}.err').read_text();assert not er,er
 with out.open('rb') as f0:
  f0.seek(-250,2);s=f0.readlines()[-1].decode().strip();assert s.startswith('STATS ');print(s)
if __name__=='__main__':run(int(sys.argv[1]))
