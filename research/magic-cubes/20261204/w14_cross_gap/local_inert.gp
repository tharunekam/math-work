readv(s)=eval(Str("[",strjoin(strsplit(s," "),","),"]"));
d=x^3-1;E=ellinit([0,0,0,0,-432*d^2]);G=[12*(x*x+x+1),36*(x+1)*(x*x+x+1)];
fun(n)={my(T=ellmul(E,G,n));(T[2]-36*d)/(6*T[1]);};
N=9;F=vector(2*N+1,i,if(i==N+1,0,fun(i-N-1)));
get(n)=F[N+1+n];
{forms(v)=my(t=apply(get,v),D=1);foreach(t,z,D=lcm(D,denominator(z)));t=apply(z->z*D,t);my(g=gcd(t));t=apply(z->z/g,t);my(m=lcm(apply(z->denominator(content(z)),t)));t=apply(z->m*z,t);my(c=gcd(apply(content,t)));apply(z->z/c,t);}
normalP(v)={my(i=1);while(i<=3&&!v[i],i++);if(i>3,error("zero projective point"));lift(v/v[i]);};
{images(t,p)=my(d=vecmax(apply(poldegree,t)),z=Mod(1,p)*t,inf=apply(a->polcoef(a,d),z));if(gcd(z)==0||poldegree(gcd(z))>0||#select(k->k!=0,inf)==0,return([]));my(V=[normalP(inf)]);for(i=0,p-1,V=concat(V,[normalP(subst(z,x,i))]));Set(V);}
{l=apply(readv,readstr(getenv("W14_SYSTEMS")));tot=0;for(i=1,#l,my(v=l[i],S=forms(v[1..3]),T=forms(v[4..6]),wit=0);
forprime(p=5,211,if(p%3!=2,next);my(a=images(S,p),b=images(T,p));if(#a&&#b&&!#setintersect(a,b),wit=p;break));print("system ",i," projective obstruction ",wit);if(wit,tot++));print("obstructions ",tot," of ",#l);}
quit;
