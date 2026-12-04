s=readstr("opposite.gp");for(i=1,6,eval(s[i]));
{check(m,n,p,u,dr,ijk)=
my(v=Mod(u,p)+Mod(1,p)*x+O(x^12),a=subst(S[ijk[1]],t,v),b=subst(S[ijk[2]],t,v),c=subst(S[ijk[3]],t,v),D=a[1]^3-b[1]^3);
if(polcoef(subst(f,t,v),0)==0||polcoef(D,0)==0,error("bad center"));
my(E=ellinit([0,0,0,0,-432*D^2]),P=W(a[1],b[1],D),Q=W(a[2],b[2],D),R=elladd(E,ellmul(E,P,m),ellmul(E,Q,n)),F=((R[2]-36*D)/(6*R[1]))^3+c[1]^3-b[1]^3);
if(valuation(F,x)!=1||lift(polcoef(F,1))!=dr,error("bad zero",[m,n,p,u]));}
{for(ix=0,2,my(ij=[[1,2,3],[1,3,2],[2,3,1]][ix+1],cap=[35,45,45][ix+1],L=readstr(Str("branch_0_",ix,".tsv")),used=Set([]),maxp=0);
for(i=1,#L,my(v=eval(Str("[",strjoin(strsplit(L[i]," "),","),"]")),m=v[1],n=v[2],p=v[3]);if(!isprime(p)||#Set([v[4],v[6],v[8]])!=3,error("row"));
for(j=0,2,if(v[4+2*j]<0||v[4+2*j]>=p,error("center"));check(m,n,p,v[4+2*j],v[5+2*j],ij));used=setunion(used,[[m,n]]);maxp=max(maxp,p));
my(expected=Set([]),h=sqrtint(cap));for(m=-h,h,for(n=-h,h,if(1<m^2+n^2&&m^2+n^2<=cap,expected=setunion(expected,[[m,n]]))));if(used!=expected||#used!=#L,error("incomplete"));
print("pair ",ij[1..2]," checked ",#L," derivatives ",3*#L," max p ",maxp));}
quit;
