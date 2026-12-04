default(parisizemax,768000000);
dbl(p)={my(a=p[1],b=p[2],q=a^3,s=b^3);[b*(2*q-s)/(q+s),a*(2*s-q)/(q+s)];};
P=[x,1];P4=dbl(dbl(P));P16=dbl(dbl(P4));LL=[1,P4[2],P16[2]];UU=[x,P4[1],P16[1]];
fer(A,B,d)=[12*d/(B-A),36*d*(B+A)/(B-A)];
deg(Y,D)={my(z=Y/D);max(poldegree(numerator(z)),poldegree(denominator(z)));};
wadd(P,Q)={my(m=(P[2]-Q[2])/(P[1]-Q[1]),xx=m^2-P[1]-Q[1]);[xx,m*(P[1]-xx)-P[2]];};
{for(i=1,2,for(j=i+1,3,
    my(D=LL[j]^3-LL[i]^3,P=fer(LL[i],LL[j],D),Q=fer(UU[i],UU[j],D));
    my(a=deg(P[2],D),b=deg(Q[2],D),c=(deg(wadd(P,Q)[2],D)-a-b)/2,Gm=[a,c;c,b]);
    print("axis ",i,j," Gram ",Gm," det(2G) ",factor(matdet(2*Gm)));
));}
quit;
