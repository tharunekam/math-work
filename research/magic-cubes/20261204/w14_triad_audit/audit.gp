read("inputs.gp");
dec(s)=eval(Str("[",strjoin(strsplit(s," "),","),"]"));
arr(v)=Mat(v)~;
{selmer(d)=my(f=factor(d),P=Vec(f[,1]),V=List());if(vecmax(Vec(f[,2]))!=1,error("nonsquarefree"));
for(i=1,#P,my(q=P[i]);if(q%3!=1,next);my(g=znprimroot(q)^((q-1)/3),row=vector(#P));for(j=1,#P,if(j!=i,my(t=Mod(P[j],q)^((q-1)/3));row[j]=if(t==1,0,if(t==g,1,2))));row[i]=-vecsum(row)%3;listput(V,row));
if(d%9==1||d%9==8,my(row=vector(#P,i,znlog(Mod(P[i],9),Mod(2,9))%3));listput(V,row));my(w=if(#V,matrank(Mod(1,3)*Mat(Vec(V)~)),0));[#P,#V,w,#P+#V-2*w-1];}
{basis(C)=my(r=C[1],d=C[2],G=C[3],E=ellinit([0,0,0,0,16*d^2]),Ord=ellinit([0,0,0,0,-432*d^2]),T=[0,4*d],V=apply(Z->[4*Z[1],8*Z[2]+if(d%2,4,0)],G));
my(f=factor(d));if(C[5]!=Vec(f[,1])||vecmax(Vec(f[,2]))!=1,error("factorization"));
if(!ellisoncurve(E,T)||ellorder(E,T)!=3||#select(P->!ellisoncurve(E,P),V),error("model"));my(ts=elltors(E));if(ts[1]!=3||elltors(Ord)[1]!=1,error("torsion"));
my(SS=selmer(d));if(SS[4]!=r,error("Selmer upper"));
my(W=concat(V,[T]),alph=matrix(r+1,#C[5],i,j,valuation(W[i][2]+4*d,C[5][j])%3));if(alph!=Mat(C[6]~),error("alpha data"));
for(i=1,#W,my(z=W[i][2]+4*d);for(j=1,#C[5],z/=C[5][j]^alph[i,j]);if(!ispower(z,3),error("unknown cube factor")));
my(t=matrank(Mod(1,3)*alph),H=Mat(C[7]~),det=abs(matdet(H)));if(det!=3^(t-1)||3^r/det!=C[10],error("kernel determinant"));
for(i=1,r,my(k=C[7][i],a=C[8][i],P=ellmul(E,T,a));if(Mod(1,3)*(concat(k,[a])*alph)!=0*vector(#C[5]),error("kernel membership"));for(j=1,r,P=elladd(E,P,ellmul(E,V[j],k[j])));
my(X=P[1],Y=P[2],c,s);if(!ispower(Y+4*d,3,&c)||!ispower(Y-4*d,3,&s)||c*s!=X,error("radicals"));my(Q=[24*d/(c-s),36*d*(c+s)/(c-s)],x=Q[1],y=Q[2],b=-432*d^2);
if(Q!=C[9][i]||!ellisoncurve(Ord,Q)||[(x+4*b/x^2)/9,y*(1-8*b/x^3)/27]!=P,error("inverse isogeny")));print("rank ",r," Selmer [cols,rows,F3rank,upper] ",SS," torsions ",[ts[1],elltors(Ord)[1]]," alpha rank ",t," projected index ",det," old ordinary index ",3^r/det);[E,V,W,alph];}
{modthree(C,U)=my(r=C[1],d=C[2],N=C[11],V=U[3],rows=matrix(r+1,r+1));if(#N!=r+1,error("character count"));
for(i=1,#N,my(tag=N[i][1],p=N[i][2],got=if(!tag,vector(r+1,k,valuation(V[k][2]+4*d,p)%3),0));if(tag,my(E=ellinit([0,0,0,0,16*d^2],p),k=(p+1)/3,W=apply(P->if(denominator(P[1])%p,ellmul(E,Mod(1,p)*P,k),[0]),V));if(!isprime(p)||p%3!=2||d%p==0||k%3==0||W[#W]==[0],error("bad 3-reduction"));got=apply(P->if(P==[0],0,if(P==W[#W],1,if(P==ellneg(E,W[#W]),2,error("unknown character")))),W));if(got!=Vec(N[i][3]),error("3 rows"));rows[i,]=got);my(det=lift(matdet(Mod(1,3)*rows)));if(!det,error("3 rank"));print("rank ",r," full F3 determinant ",det);}
{nonthree(C,U)=my(r=C[1],d=C[2],cap=C[4],rows=apply(dec,readstr(Str("../w14_constructive/triad26/nonthree",r,".rows"))),V=U[2],at=1,tot=0,two=0,mx=0);
forprime(l=2,cap,if(l==3,next);my(N=matrix(r,r));for(i=1,r,my(v=rows[at],p=v[2],k=(p+1)/l);at++;if(#v!=r+2||v[1]!=l||!isprime(p)||p%3!=2||d%p==0||type(k)!="t_INT"||k%l==0,error("row admissibility"));
my(E=ellinit([0,0,0,0,16*d^2],p),P=apply(Q->if(denominator(Q[1])%p,ellmul(E,Mod(1,p)*Q,k),[0]),V),j=1);while(P[j]==[0],j++);
if(ellmul(E,P[j],l)!=[0],error("image order"));for(h=1,r,if(v[h+2]<0||v[h+2]>=l||P[h]!=ellmul(E,P[j],v[h+2]),error("wrong finite row"));
N[i,h]=v[h+2]);mx=max(mx,p));if(matrank(Mod(1,l)*N)!=r,error("dependent rows"));if(l==2,two=lift(matdet(Mod(1,2)*N)));tot++);if(at!=#rows+1,error("extra rows"));
print("rank ",r," exhaustive nonthree primes ",tot," all rows ",#rows," index two determinant ",two," max reduction ",mx);}
{for(i=1,#Cases,my(C=Cases[i],U=basis(C));modthree(C,U);nonthree(C,U));}
quit;
