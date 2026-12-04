default(parisize,150000000);
p=103; h=Mod(1,p); j=Mod(1,p)*t; V=vector(3);
{for(i=0,4,
 if(i%2==0,V[1+i/2]=[h,j]);
 if(i<4, a=h^3; b=j^3; g=a+b; v=j*(2*a-b)/g; j=h*(2*b-a)/g; h=v);
)}
{for(row=1,2,for(k=1,3,
 a=1/V[1+k%3][row]^3;b=1/V[1+(k+1)%3][row]^3;c=1/V[k][row]^3;
 s=lcm(denominator(a),lcm(denominator(b),denominator(c)));
 a=s*a;b=s*b;c=s*c;
 H=a^2-a*b+a*c+b^2-2*b*c+c^2;
 J=3*(a-b-c)*(a-b+c);
 K=4*a^2-10*a*b+a*c+4*b^2+b*c+4*c^2;
 L=a^2-a*b-2*a*c+b^2+b*c+c^2;
 F=H*x^4+J*x^3+K*x^2+J*x+L;
 del=poldisc(F,x);
 gd=gcd(del,deriv(del,t));sf=del/gd;single=sf/gcd(sf,gd);
 print("row ",row," negative axis ",k," primitive coeff degrees ",vector(3,i,poldegree([a,b,c][i],t))," quartic discriminant deg ",poldegree(del,t)," simple-root count ",poldegree(single,t));
))}
quit
