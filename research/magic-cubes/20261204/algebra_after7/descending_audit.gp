default(parisizemax,536870912);
dbl(P)={my(u=P[1],l=P[2],q=u^3,s=l^3);[l*(2*q-s)/(q+s),u*(2*s-q)/(q+s)];};
a4=dbl(dbl([x,1]));a16=dbl(dbl(a4));L=[1,a4[2],a16[2]];
rts(f)=if(type(f)=="t_POL",nfroots(,f),[]);
print("finite rational zeros of lower roots ",vector(3,i,rts(numerator(L[i])))," finite poles ",vector(3,i,rts(denominator(L[i]))));
print("finite rational zero sets of gaps ",vector(3,i,nfroots(,numerator(L[[2,3,3][i]]^3-L[[1,1,2][i]]^3))));
\\ Independent modular recursion in s=u^3 for the cubed entries, direct derivatives at s=-2,-6.
double_c(P)={my(a=P[1],b=P[2],q=(a+b)^3);[b*(2*a-b)^3/q,a*(2*b-a)^3/q];};
Q=Mod(1,19)*[s,1];q4=double_c(double_c(Q));q16=double_c(double_c(q4));
{for(i=1,2,my(g=[q4[2]-1,q16[2]-1][i]);for(j=1,2,my(a=-[2,6][j],val=subst(g,s,a),slope=subst(deriv(g,s),s,a));if(val||!slope,error("bad branch"));print("gap ",i," root u^3=",a," cubed-parameter derivative ",lift(slope))));}
print("two cubic polynomials have no linear roots ",vector(2,i,sum(t=0,18,if((t^3+[2,6][i])%19==0,1,0))));
print("norms 6th powers ",vector(3,i,lift(Mod([1/2,5,2][i],19)^6)));
quit;
