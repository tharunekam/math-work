from bases import *
def points(r,H):
 q=json.loads((h/f'base{r}.json').read_text());d=q['D'];U,Q=(h/f'gram{r}.log').read_text().splitlines()[:2]
 pp='['+','.join('['+','.join(f'{F(a)}' for a in z)+']' for z in q['ordinary'])+']';out=Path('/dev/shm')/f'w14triad{r}_{H}.points'
 f=h/f'points{r}_{H}.gp';s=f'''D={d};r={r};U={U};Q={Q}; E=ellinit([0,-432*D^2]);P={pp};H={H}; split=r\\2;
 lcomb(c,G)={{my(v=[0]);for(i=1,#c,if(c[i],v=elladd(E,v,ellmul(E,G[i],c[i]))));v}};
 B=vector(r,i,lcomb(Vec(U[,i]),P));small=vector(r,i,vector(31,j,ellmul(E,B[i],j-16)));chs=[Map(),Map()];
 part(c,st,which)={{my(a);if(mapisdefined(chs[which],c,&a),return(a));a=[0];for(i=1,#c,if(abs(c[i])>15,error("coefficient cap"));if(c[i],a=elladd(E,a,small[i+st][16+c[i]])));mapput(chs[which],c,a);a}};
 M=qfminim(Q,H*10^6,3000000,2);V=M[3];if(M[1]!=2*matsize(V)[2],error("incomplete qfminim"));pos=0;good=0;
 {{for(j=1,matsize(V)[2],my(c=Vec(V[,j]),R=elladd(E,part(c[1..split],0,1),part(c[split+1..r],split,2)),X=R[1],Y=abs(R[2]));if(Y>=36*D,next);my(a=(36*D+Y)/(6*X),b=(36*D-Y)/(6*X),t=a/b);if(a^3+b^3!=D,error("incorrect Fermat point"));pos++;
 if(r==9 && (valuation(t-1,3)<3),next);if(r==10 && (valuation(t-1,41)<1),next);good++;print(numerator(a)," ",denominator(a)," ",numerator(b)," ",denominator(b)," ",numerator(t)," ",denominator(t)," ",if(R[2]<0,-1,1)," ",c));}}
 print("STATS ",[r,H,M[1],pos,good]);quit;
 '''
 f.write_text(s);gp=root/'elliptic/runtime/usr/bin/gp'
 with out.open('w') as fo,(h/f'points{r}_{H}.err').open('w') as e:ret=subprocess.run([str(gp),'-q','-s','900000000',str(f)],stdout=fo,stderr=e)
 er=(h/f'points{r}_{H}.err').read_text();assert not er,er
 with out.open('rb') as f0:
  try:f0.seek(-250,2)
  except OSError:f0.seek(0)
  stats=f0.readlines()[-1].decode().strip()
 assert stats.startswith('STATS ');print(stats,flush=True)
if __name__=='__main__':points(int(sys.argv[1]),int(sys.argv[2]))
