readv(z)=eval(Str("[",strjoin(strsplit(z," "),","),"]"));
d=x^3-1;E=ellinit([0,0,0,0,-432*d^2]);G=[12*(x^2+x+1),36*(x+1)*(x^2+x+1)];
raw(n)={my(T=ellmul(E,G,n));(T[2]-36*d)/(6*T[1]);};
N=9;F=vector(2*N+1,i,if(i==N+1,0,raw(i-N-1)));
get(n)=F[N+1+n];
{triple(ind)=my(v=apply(get,ind),den=1);foreach(v,z,den=lcm(den,denominator(z)));v=apply(z->den*z,v);my(g=gcd(gcd(v[1],v[2]),v[3]));apply(z->z/g,v);}
{row(ind,r)=my(v=vector(3,i,subst(get(ind[i]),x,r)),u=vector(3,i,-subst(get(-ind[i]),x,r)));if(!v[1],return([]));concat(v/v[1],u/v[1]);}
{crosscheck(q,idx)=my(a=q[1..3],b=q[4..6],A=apply(get,a),B=subst(apply(get,b),x,y),e=numerator(A[2]/A[1]-B[2]/B[1]),f=numerator(A[3]/A[1]-B[3]/B[1]),g=gcd(e,f),ex=0,fib=0,rat=0,wit=0);
if(poldegree(g,x)+poldegree(g,y)>0,print("component ",idx," ",q," ",factor(g)[,1]~);e=e/g;f=f/g);
my(R=polresultant(e,f,y));if(R==0,error("resultant"));
my(bad=x*(x^2-1));foreach(a,n,foreach([get(n),get(-n)],p,bad=lcm(bad,numerator(p)*denominator(p))));
my(h=gcd(R,bad));while(poldegree(h)>0,R=R/h;h=gcd(R,bad));
if(poldegree(R)<1,print("system ",idx," ",q," degree 0 finite 0 raw 0 witnesses 0");return);
R=R/gcd(R,deriv(R));my(X=nfroots(,R));foreach(X,r,my(rv=row(a,r));if(!#rv||vecmin(rv)<=0||#Set(rv)!=6,next);my(ee=subst(e,x,r),ff=subst(f,x,r));if(ee==0&&ff==0,print("vertical ",idx," ",r);fib++;next);my(H=gcd(ee,ff));if(poldegree(H,y)<1,next);
foreach(nfroots(,H),s,if(s==0||abs(s)==1,next);my(sv);iferr(sv=row(b,s),err,next);if(!#sv||vecmin(sv)<=0||#Set(sv)!=6,next);
if(rv[1..3]!=sv[1..3],next);rat++;my(Z=concat(rv,sv[4..6]));if(#Set(Z)==9,wit++;print("WITNESS ",q," ",[r,s]," ",Z))));
print("system ",idx," ",q," degree ",poldegree(R)," finite ",#X," raw ",rat," witnesses ",wit," vertical ",fib);}
{L=apply(readv,readstr(getenv("W14_SYSTEMS")));a0=eval(getenv("W14_FIRST"));b0=min(#L,eval(getenv("W14_LAST")));for(i=a0,b0,crosscheck(L[i],i));}
quit;
