globmask43(z) = {
  my(vals=vector(#charplaces43,k,my(pk=charplaces43[k],p=pk[1],j=pk[2]);if(!p,idealval(m18,z,s18[j])%2,my(pr=idealprimedec(m18,p)[j],vv=idealval(m18,z,pr));if(vv%2,error("global coordinate not unramified"));!issquare(nfmodpr(m18,z/p^vv,nfmodprinit(m18,pr))))));
  return(lift(matsolve(Mod(rankseen,2),Col(vals))));
}
ker43=lift(matker(Mod(localrows43,2)));
knownmasks=vector(2,i,globmask43(up43(knownMin[i][1])-thetaMin));
for(i=1,2,if(norml2((localrows43*knownmasks[i])%2),error("known point excluded")));
print("KERNEL MASKS ",vector(matsize(ker43)[2],i,println43(ker43[,i],2)));
print("KNOWN MASKS ",vector(2,i,println43(knownmasks[i],2)));
for(i=1,#gen18,print("EXPLICIT UNIT ",i," ",lift(gen18[i])));
