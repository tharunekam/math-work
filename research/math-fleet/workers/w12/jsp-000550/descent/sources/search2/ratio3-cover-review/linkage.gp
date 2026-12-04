pol=sum(j=1,#raw[1],raw[1][j]*y^(j-1));K=nfinit(pol);
if(!polisirreducible(pol)||K.disc!=28249432526705625000000000000,error("wrong pair field"));
cv(v)=Mod(sum(j=1,#v[2],v[2][j]*y^(j-1))/v[1],pol);
cp(v)=sum(j=1,#v,cv(v[j])*x^(j-1));
QP=cp(raw[2]);VP=cp(raw[3]);
H=81*subst(9*x^6+48*x^5-150*x^3+48*x+81,x,x/3);
if(QP*VP!=H || poldegree(QP)!=2 || poldegree(VP)!=4 || K.sign!=[3,6],error("wrong pair field factors"));
{
for(k=1,1,my(tw=raw[4][k],T0=tw[2],de=cv(tw[3]),q=cv(tw[4]),g=cp(tw[5]),abc=apply(cv,tw[6]),ct=tw[7]);
 if(de!=subst(QP,x,T0) || g!=subst(VP,x,x+T0)/de || q^2!=polcoef(g,0),error("twisted quartic mismatch"));
 my(a=polcoef(g,4),b=polcoef(g,3),c=polcoef(g,2),d=polcoef(g,1));
 if(abc!=[c,b*d-4*q^2*a,q^2*b^2+a*d^2-4*q^2*a*c],error("elliptic model mismatch"));
 my(ec=ellinit([0,abc[1],0,abc[2],abc[3]],K),A=0);
 my(xx=d^2/(4*q^2)-c,anchor=[xx,(-d*xx-2*q^2*b)/(2*q)]);
 if(!ec.disc || !ellisoncurve(ec,anchor),error("singular curve or bad anchor"));
 if(#nfroots(K,x^2-a),error("unexpected quartic infinity point"));
 for(i=1,#ct,
   my(t=ct[i][1]/ct[i][2],w=cv(ct[i][3]),pt=apply(cv,ct[i][4..5]),z=3*t-T0);
   if(!ellisoncurve(ec,pt) || w^2!=subst(g,x,z),error("off-curve generator"));
   if(!z,if(i!=1 || w!=-q || pt!=anchor,error("incorrect opposite base"));A=pt,
     my(plus=0,minus=0);
     forstep(s=-1,1,2,my(X=(2*q*(s*w+q)+d*z)/z^2,Y=((X^2-4*q^2*a)*z-d*X-2*q^2*b)/(2*q));if(s==1,plus=[X,Y],minus=[X,Y]));
     if(plus!=pt || !ellisoncurve(ec,minus) || elladd(ec,pt,minus)!=A,error("incorrect lift or involution"))));
 print("EXACT ",[tw[1],#ct,T0,0]));
}
