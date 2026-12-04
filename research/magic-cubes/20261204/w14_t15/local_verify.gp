read("verify_primes.gp");
P=[121582267716,42203758351845636];Q=[164250273756,66445969995525996];D=193062509277365;A=(1023254724^3-226456877^3)/21174^3;
{for(ip=1,#pr,my(p=pr[ip],E=ellinit([0,0,0,0,-432*D^2],p),P1=P*Mod(1,p),Q1=Q*Mod(1,p));
my(n=ellorder(E,P1),ordQ=ellorder(E,Q1),pp=vector(n,i,ellmul(E,P1,i-1)),m=Map(),j0=0,lam=-1);
for(i=1,n,mapput(m,lift(pp[i]),i-1));for(j=1,ordQ,my(v);if(mapisdefined(m,lift(ellmul(E,Q1,j)),&v),j0=j;lam=v;break));
if(j0<1,error("invalid generator relation"));
my(lp=vector(j0),cs=vector(p,i,0));for(i=0,p-1,cs[(i^3%p)+1]=1);
for(j=0,j0-1,my(S=ellmul(E,Q1,j),acc=0);for(i=0,n-1,my(T=elladd(E,S,pp[i+1]),ok);if(T==[0]||T[1]==0,ok=1,ok=cs[lift(((T[2]-36*D)/(6*T[1]))^3-A)+1]);acc=acc*2+ok);lp[j+1]=Strprintf("%x",acc));
print(p," ",n," ",j0," ",lam," ",strjoin(lp,",")));}
quit;
