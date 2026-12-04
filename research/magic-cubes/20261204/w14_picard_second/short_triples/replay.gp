s=readstr("../opposite.gp");for(i=1,6,eval(s[i]));
E=ellinit([0,0,0,0,-432*d^2]);A=p;B=q;
Ind=[[-3,-2],[-2,-3],[0,1],[0,2],[1,-1],[1,0],[1,1]];S=vector(#Ind,i,row(elladd(E,ellmul(E,A,Ind[i][1]),ellmul(E,B,Ind[i][2]))));
{check(m,n,p,u,dr,ijk)=
my(v=Mod(u,p)+Mod(1,p)*x+O(x^9),a=subst(S[ijk[1]],t,v),b=subst(S[ijk[2]],t,v),c=subst(S[ijk[3]],t,v),D=a[1]^3-b[1]^3);
if(polcoef(subst(f,t,v),0)==0||polcoef(D,0)==0,error("bad center"));
my(C=ellinit([0,0,0,0,-432*D^2]),P=W(a[1],b[1],D),Q=W(a[2],b[2],D),R=elladd(C,ellmul(C,P,m),ellmul(C,Q,n)),v0=((R[2]-36*D)/(6*R[1]))^3+c[1]^3-b[1]^3);
if(valuation(v0,x)!=1||lift(polcoef(v0,1))!=dr,error("bad zero",[m,n,p,u]));}
{L=readstr("bounds.log");nb=0;total=0;maxpr=0;trip=Set([]);
for(k=1,#L,my(s=strsplit(L[k]," "));if(s[1]!="triple",next);
my(ij=vector(3,j,eval(s[j+1])),cap=eval(s[#s]),rows=readstr(Str("branch_0_",nb,".tsv")),used=Set([]),mx=0);nb++;
for(i=1,#rows,my(v=eval(Str("[",strjoin(strsplit(rows[i]," "),","),"]")),m=v[1],n=v[2],p=v[3]);if(!isprime(p)||#Set([v[4],v[6],v[8]])!=3,error("row"));
for(j=0,2,if(v[4+2*j]<0||v[4+2*j]>=p,error("center"));check(m,n,p,v[4+2*j],v[5+2*j],ij));used=setunion(used,[[m,n]]);mx=max(mx,p));
my(expected=Set([]),h=sqrtint(cap));for(m=-h,h,for(n=-h,h,if(1<m^2+n^2&&m^2+n^2<=cap,expected=setunion(expected,[[m,n]]))));if(used!=expected||#used!=#rows,error("incomplete"));
print("triple ",ij," cap ",cap," indices ",#rows," derivatives ",3*#rows," max p ",mx);maxpr=max(maxpr,mx);total+=#rows;trip=setunion(trip,[vecsort(ij)]));
if(nb!=35||#trip!=35,error("missing triple"));print("total ",nb," triples ",total," indices ",3*total," derivatives max prime ",maxpr);}
quit;
