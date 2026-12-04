if(type(jprime)!="t_INT",jprime=2);
\\ Good-prime Mordell-Weil sieve on the genus-two Jacobian. The identity is [1,0].
fJ=9*x^6+32*x^5-100*x^3+32*x+36;
neutralJ()=[x^0*Mod(1,pJ),x^0*Mod(0,pJ)];
negJ(d)=[d[1],-d[2]];
monicJ(u)=u/pollead(u);
addJ(a,b)={
 if(poldegree(a[1])==0,return(b));if(poldegree(b[1])==0,return(a));
 my(e=gcdext(a[1],b[1]),h=gcdext(e[3],a[2]+b[2]),d=h[3]);
 my(U=monicJ((a[1]*b[1])/d^2),V=(h[1]*(e[1]*a[1]*b[2]+e[2]*b[1]*a[2])+h[2]*(a[2]*b[2]+fjJ))/d%U);
 while(poldegree(U)>2,U=monicJ((fjJ-V^2)/U);V=(-V)%U);
 if(poldegree(U)==0,return(neutralJ()));if((fjJ-V^2)%U!=0,error("invalid reduced divisor"));return([U,V]);
}
mulJ(a,n)={my(b=neutralJ());while(n,if(n%2,b=addJ(a,b));n>>=1;if(n,a=addJ(a,a)));return(b);}
mpJ(t,z,inf)={if(inf,return([x,z*leadJ^2]));if(t==rootJ,return(neutralJ()));my(u=1/(t-rootJ));return([x-leadJ*u,z*leadJ^2*u^3]);}
fcentJ(X)=X*(X^2-1)*(X^2-4);
append2j(gen)={
 if(mapisdefined(bkeys,gen),return());
 my(Q=gen,k=1,rel);while(!mapisdefined(bkeys,Q,&rel),Q=addJ(Q,gen);k++;if(k>bsize,error("generator cycle overflow")));
 listput(bords,k);listput(brels,rel);my(old=#blocks,vn=vector(k*old,h,if(h<=old,blocks[h],0)));Q=neutralJ();
 for(j=1,k-1,Q=addJ(Q,gen);for(i=1,old,my(R=addJ(blocks[i],Q));vn[j*old+i]=R;mapput(bkeys,R,j*old+i-1)));
 blocks=vn;if(#blocks>bsize,error("too many Sylow elements"))
}
intFp2(z,p)={my(h=select(i->z==i,[0..p-1]));if(#h!=1,error("element not in base"));return(h[1])}
Jgroup(p)={
 pJ=p;my(f=Mod(1,p)*fJ,fac=factormod(f,p)[,1],d=poldegree(fac[1]));if(d==1,rootJ=-polcoef(fac[1],0),rootJ=ffgen(subst(lift(fac[1]),x,y)*Mod(1,p),'y));
 leadJ=subst(deriv(f),x,rootJ);fjJ=simplify(leadJ^4*(x/leadJ)^6*subst(f,x,rootJ+leadJ/x));
 if(poldegree(fjJ)!=5||pollead(fjJ)!=1,error("bad odd model"));
 my(n=subst(hyperellcharpoly(f),x,1),co=n/jprime^valuation(n,jprime),O=mpJ(0,Mod(3,p),1),G=vector(4),gp=[[-1,9],[1,3],[2,30]]);
 bsize=n/co;blocks=[neutralJ()];bkeys=Map();mapput(bkeys,blocks[1],0);bords=List();brels=List();
 for(k=1,4,my(P=if(k==4,mpJ(0,Mod(-3,p),1),mpJ(Mod(gp[k][1],p),Mod(gp[k][2],p),0)));G[k]=mulJ(addJ(P,negJ(O)),co);append2j(G[k]));
 for(t=0,p-1,if(#blocks==bsize,break);my(rt);if(issquare(subst(f,x,Mod(t,p)),&rt),append2j(mulJ(addJ(mpJ(Mod(t,p),rt,0),negJ(O)),co))));
 if(#blocks<bsize,
  my(ff=ffgen(ffinit(p,2),'v),steps=0);
  for(k=1,p^2-1,if(#blocks==bsize,break);my(t=k%p+(k\p)*ff);if(t==t^p,next);
   my(z);if(!issquare(subst(fJ,x,t),&z),next);
   my(U=x^2-Mod(intFp2(t+t^p,p),p)*x+Mod(intFp2(t*t^p,p),p));if(subst(U,x,rootJ)==0,next);
   my(c=Mod(intFp2((z-z^p)/(t-t^p),p),p),b=Mod(intFp2(z-c*t,p),p));
   my(un=monicJ(simplify(x^2*subst(U,x,rootJ+leadJ/x))),vn=simplify((c*(rootJ+leadJ/x)+b)*x^3/leadJ)%un);
   if((fjJ-vn^2)%un,error("bad quadratic divisor"));
   append2j(mulJ(addJ([un,vn],negJ(mulJ(O,2))),co));steps++));
 if(#blocks!=bsize,error("Sylow incomplete at ",p));
 my(ls);if(type(extraloc)=="t_LIST",ls=mapget(extraloc,p),
my(fib=vector(p,i,List()));ls=Set([[p,3],[p,p-3],[2,(-30)%p]]);for(Y=0,p-1,listput(fib[1+fcentJ(Y)%p],Y));
 for(X=1,p-1,my(ys=fib[1+2*fcentJ(X)%p]);for(j=1,#ys,my(t=ys[j]/Mod(X,p),z=2*(t^5-2)*X^2-5*(t^3-2));ls=setunion(ls,[[lift(t),lift(z)]]))));
 my(loc=vector(#ls,i,my(t=ls[i][1],z=ls[i][2],P=mpJ(Mod(t,p),Mod(z,p),t==p),R=mulJ(addJ(P,negJ(O)),co));[t,z,mapget(bkeys,R)]));
 print("JGROUP ",[p,n,co,Vec(bords),Vec(brels),vector(4,i,mapget(bkeys,G[i])),loc]);
}
my(ps=Vec(extraloc));for(i=1,#ps,Jgroup(ps[i]));
