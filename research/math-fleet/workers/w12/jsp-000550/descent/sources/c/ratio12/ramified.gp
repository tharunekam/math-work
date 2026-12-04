\\ Work in the tame cubic with ppi^3=2; an unramified quadratic supplies the other two nodes.
precLoc=180; ppi=Mod(y,y^3-2); ome=Mod(z,z^2+z+1);ppiu=Mod(y,y^3-2)*(1+O(2^precLoc));
discU=9*x^6+96*ppi*x^5-150*x^3+12*ppi^2*x+81;
critU=deriv(discU)/2;
vbase(v)={my(q=lift(v));return(vecmin(vector(max(1,poldegree(q)+1),j,valuation(polcoef(q,j-1),2))));}
vr(v)={my(q=lift(v));return(vecmin(vector(3,j,3*vbase(polcoef(q,j-1))+j-1)));}
{for(i=1,3,my(u=[1,ome,ome^2][i]*(1+O(2^precLoc))+ppi*0);for(j=1,8,u-=subst(critU,x,u)/subst(deriv(critU),x,u));print("THICK ",[i,vr(subst(discU,x,u)/4)]));}
