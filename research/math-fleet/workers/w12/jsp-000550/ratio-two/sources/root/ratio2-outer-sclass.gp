f=x^6-2*x^5-165*x^4+10*x^3+1955*x^2+732*x-7659;
b=bnfinit(f,1);nf=b.nf;
if(b.cyc!=[2],error("unexpected provisional class presentation"));
c=bnfcertify(b,1);if(c!=1,error("class quotient not certified"));
g=b.gen[1];r=bnfisprincipal(b,idealpow(nf,g,2),1);
if(r[1]!=[0]~,error("bad generator relation"));
if(idealhnf(nf,idealpow(nf,g,2))!=idealhnf(nf,r[2]),error("generator relation HNF failed"));
print("CLASS QUOTIENT CERTIFIED ",c);print("GENERATOR SQUARE PRINCIPAL ",lift(nfbasistoalg(nf,r[2])));
sp=concat(vector(4,i,idealprimedec(nf,[2,3,5,509][i])));found=0;
{
for(i=1,#sp,
 my(q=sp[i],v=bnfisprincipal(b,q,1),a=nfbasistoalg(nf,v[2]));
 if(idealhnf(nf,q)!=idealhnf(nf,idealmul(nf,a,idealpow(nf,g,v[1][1]))),error("S-prime relation HNF failed"));
 if(v[1][1]%2,found=1);
 print("S PRIME ",[i,q.p,q.e,q.f,v[1][1],lift(a)]));
}
if(!found,error("no odd S generator"));
print("OUTER S CLASS ODD CERTIFIED ",#sp);
