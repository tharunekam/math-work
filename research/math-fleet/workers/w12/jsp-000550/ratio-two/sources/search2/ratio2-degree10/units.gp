unitV(z)={my(v=vector(10,j,polcoef(lift(z),j-1)),d=denominator(v));return([d,d*v]);}
print("FUNDAMENTAL UNIT CANDIDATES ",vector(#b.fu,i,unitV(b.fu[i])));
print("CLASS GENERATOR ",b.gen);print("TORSION ",b.tu);
default(realprecision,100);
print("REGULATOR APPROX ",bnfinit(f,1).reg);
{
for(i=1,#ss,my(vv=bnfisprincipal(b,ss[i],1),ex=vv[1],alpha=vv[2],lhs=idealhnf(n,alpha));
 for(j=1,#ex,lhs=idealmul(n,lhs,idealpow(n,b.gen[j],ex[j])));
 if(idealhnf(n,lhs)!=idealhnf(n,ss[i]),error("unverified S-prime relation"));
 print("S PRIME ",[i,ss[i].p,Vec(ex),unitV(nfbasistoalg(n,alpha))]));
}
