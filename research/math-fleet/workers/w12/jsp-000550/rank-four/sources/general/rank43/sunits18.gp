
m18=bnfinit(subst(pol18,x,y),1); l6=bn;
s18=concat(vector(#qs,i,idealprimedec(m18,qs[i])));
raw18=bnfunits(m18,s18)[1];
redmat18=vector(#raw18,i,my(f=raw18[i]);f[,2]=f[,2]%2;f);
gen18=vector(#raw18,i,nfbasistoalg(m18,nffactorback(m18,redmat18[i])));
if(#gen18!=m18.r1+m18.r2+#s18,error("wrong S-unit count"));
print("S-unit dimensions ",[#s18,#gen18]);
println43(v,p)=sum(i=1,#v,(v[i]%p)*2^(i-1));
rankseen=matrix(0,#gen18); nrows=0; charplaces43=List();
addrow43(row43)={my(rn=matconcat([rankseen;Mat(row43)]));if(matrank(Mod(rn,2))==nrows,return(0));rankseen=rn;nrows++;return(1)}
for(j=1,#s18,my(row43=vector(#gen18,i,idealval(m18,gen18[i],s18[j])%2));if(addrow43(row43),listput(charplaces43,[0,j]);print("valuation row ",j," mask ",println43(row43,2))));
forprime(p=11,1000,if(!setsearch(qs,p),my(prs=idealprimedec(m18,p));for(j=1,#prs,if(sum(ii=1,#gen18,abs(idealval(m18,gen18[ii],prs[j]))),next);my(md=nfmodprinit(m18,prs[j]),row43=vector(#gen18,i,!issquare(nfmodpr(m18,gen18[i],md))));if(addrow43(row43),listput(charplaces43,[p,j]);print("character row ",[p,j]," mask ",println43(row43,2)));if(nrows==#gen18,break(2)))));
if(nrows!=#gen18,error("incomplete independence"),print("rank full ",nrows));
