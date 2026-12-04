s=readstr("opposite.gp");for(i=1,7,eval(s[i]));
rad(u)=u/gcd(u,deriv(u));
supp(v)=rad(numerator(v)*denominator(v));
ram(v)={my(m=model(v));m[2]*m[3];};
H(v)=max(poldegree(numerator(v)),poldegree(denominator(v)));
{for(i=1,2,for(j=i+1,3,my(k=6-i-j,l=S[i][1],m=S[j][1],r=S[k][1],D=l^3-m^3,A=m^3-r^3,B=l^3-r^3,F=model(D),br=lcm(ram(D),lcm(ram(A),ram(B))),bad=lcm(supp(A/D),supp(B/D)),sr=poldegree(gcd(br,bad)),su=poldegree(bad)-sr,N=poldegree(br),rin=0,din=0);
foreach([A,B,D],v,if((poldegree(numerator(v))-poldegree(denominator(v)))%3,rin=1));foreach([A/D,B/D],v,if(poldegree(numerator(v))!=poldegree(denominator(v)),din=1));N+=rin;sr+=rin*din;su+=(1-rin)*din;
my(ra=H(A/D),cap=9*(-1+N+su+sr/3)-ra,eig=if(j==2,42,33));print("pair ",[i,j]," N,sr,su,H(A/D) ",[N,sr,su,ra]," rational,canonical norms ",[floor(cap/eig),floor((cap+27)/eig)]);print("disc bad primes ",factor(poldisc(F[2]*F[3]*f))[,1]~);));}
quit;
