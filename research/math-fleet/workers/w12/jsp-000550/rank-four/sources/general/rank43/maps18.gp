\\ Requires norm43_field, norm43_elliptic, field18, sunits18, all in one process.
ff18=Mod(y,m18.pol);
embs43=nfroots(m18,subst(red[1],x,'x)); if(#embs43!=2,error("unexpected embeddings"));
emb6=embs43[1];
up43(v)=subst(lift(v),x,emb6);
secondbranch=nfroots(m18,x^3+up43(32-20*si)*x^2+up43(-1512+216*si)*x+up43(-2916+11664*si));
if(#secondbranch!=1,error("complementary root failure"));
roote=up43(d0*barh0)/(secondbranch[1]-up43(theta43));
if(roote^3+up43(E43.a2)*roote^2+up43(E43.a4)*roote+up43(E43.a6),error("wrong Kummer root"));
above43(prs,pr6)=select(pr->idealval(m18,up43(nfbasistoalg(bn,pr6[2])),pr)>0,prs);
\\ Select correctly from the full primes above p by contracting a two-generator ideal.
normrows43=matrix(0,#gen18);nrank43=0;
{
forprime(p=11,600,if(!setsearch(qs,p),my(ps6=idealprimedec(bn,p),ps18=idealprimedec(m18,p),chs=vector(#ps18,j,my(md=nfmodprinit(m18,ps18[j]));vector(#gen18,i,my(vv=idealval(m18,gen18[i],ps18[j]));if(vv%2,error("odd normalized valuation at good prime"));!issquare(nfmodpr(m18,gen18[i]/p^vv,md)))));
for(j=1,#ps6,my(places=above43(ps18,ps6[j]),matbit=vector(#gen18));
for(k=1,#ps18,if(setsearch(Set(places),ps18[k]),matbit=(matbit+chs[k])%2));
my(aug=matconcat([normrows43;Mat(matbit)]));
if(matrank(Mod(aug,2))>nrank43,normrows43=aug;nrank43++;print("norm character ",[p,j]," mask ",println43(matbit,2)));if(nrank43==18,break(2)))));
}
print("rank of necessary norm restrictions ",nrank43);
