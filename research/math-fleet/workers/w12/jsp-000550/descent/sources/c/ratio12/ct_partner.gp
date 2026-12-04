\\ The only candidate beyond B surviving both dyadic places is mask 14.
{
my(pr=idealprimedec(pairnf,13)[2],u=nfbasistoalg(pairnf,pr[2]),red=nfmodprinit(pairnf,pr),f=ctQuart(14),scale=vecmin(vector(4,j,if(polcoef(f,4-j),floor(idealval(pairnf,polcoef(f,4-j),pr)/j),+oo))));
f=subst(f,x,u^scale*x)/(u^(4*scale)*de117);
my(vals=vector(5,i,idealval(pairnf,polcoef(f,5-i),pr)));
if(vecmin(vals)<0||vals[1]!=0,error("nonprimitive leading unit"));
my(bar=Pol(vector(5,i,nfmodpr(pairnf,polcoef(f,5-i),red))),fac=factor(bar));
if(matsize(fac)!=[1,2]||poldegree(fac[1,1])!=2||fac[1,2]!=2||issquare(pollead(bar)),error("no finite obstruction"));
print("PARTNER EXCLUDED ",[pr[1],2,pr[3],pr[4],scale,vals,fac[1,1],fac[1,2],pollead(bar)]);
}
