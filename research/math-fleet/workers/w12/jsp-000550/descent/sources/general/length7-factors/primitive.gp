setrand(677);
for(i=1,3,my(p=[11,13,17][i]);for(e=1,6,my(g=ffprimroot(ffgen(ffinit(p,e,'x),'a)),po=liftall(minpoly(g)));if(fforder(g)!=p^e-1,error("order"));print(p," ",e," ",concat(vector(e,i,Str(polcoef(po,i-1)," "))))));
