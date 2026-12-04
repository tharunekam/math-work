\\ At both degree-four obstructions the entire chart has an odd valuation.
{for(j=3,4,my(pr=relP[j],u=nfbasistoalg(pairnf,pr[2]),red=nfmodprinit(pairnf,pr),f=ctQuart(2),scale=-1);
 f=subst(f,x,u^scale*x)/(u^(4*scale)*chi29);
 my(g=[f,subst(f,x,u*x),subst(simplify(x^4*subst(f,x,1/x)),x,u*x)],mm=[1,3,1],deg=[4,0,0],out=List());
 for(k=1,3,my(h=g[k],m=vecmin(vector(5,i,idealval(pairnf,polcoef(h,5-i),pr))),p=Pol(vector(5,i,nfmodpr(pairnf,polcoef(h/u^m,5-i),red))));
 if(m!=mm[k]||poldegree(p)!=deg[k]||p!=pollead(p)*x^deg[k],error("chart does not certify odd valuations"));listput(out,[m,p]));
 print("REL COMPLETE OBSTRUCTION ",[j,pr[3],pr[4],Vec(out)]));}
