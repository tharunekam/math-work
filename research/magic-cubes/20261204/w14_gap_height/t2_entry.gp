c=[37734,169233,293266];u=[188670,225777,317098];d=c[3]^3-c[2]^3;
E=ellinit([0,0,0,0,-432*d^2]);g=[1971300480276,2735173502481509172];h=[2677437965748,4360542406966336500];if(!ellisoncurve(E,g)||!ellisoncurve(E,h),error("basis mismatch"));
height(t)={my(v=ellmul(E,t,8)[2]/(36*d),k=logint(max(abs(numerator(v)),denominator(v)),2));[(k-4)/64,(k+5)/64];};
v=height(g);w=height(h);s=height(elladd(E,g,h));H0=(s[1]-v[2]-w[2])/2;H1=(s[2]-v[1]-w[1])/2;lower=min(v[1],w[1])-max(abs(H0),abs(H1));
if(lower<=0,error("poor basis"));print("canonical diagonal intervals ",v," ",w," offdiag ",[H0,H1]," eigenvalue at least ",lower);
{A=vecmax(u);cap=2^16*6*A^2*(2*A*(A+1))^3;bits=logint(cap,2)+1;N=floor((bits+5)/lower);lim=sqrtint(N);tested=0;found=Set([]);
for(i=-lim,lim,for(j=-lim,lim,if(i^2+j^2==0||i^2+j^2>N,next);my(T=elladd(E,ellmul(E,g,i),ellmul(E,h,j)),n3=(T[2]+36*d)/(6*T[1]),n2=(T[2]-36*d)/(6*T[1]),q=n2^3+c[1]^3-c[2]^3,z);
tested++;if(n2<=0||n3<=0||q<=0||!ispower(q,3,&z),next);if(n3^3-n2^3!=d,error("opposite pairs"));found=setunion(found,[[z,n2,n3]]);print("positive completion ",[i,j]," ",[z,n2,n3])));
if(found!=Set([c,u]),error("unexpected solution",found));print("cap bits ",bits," norm cap ",N," examined ",tested," all positive columns ",#found);}
quit;
