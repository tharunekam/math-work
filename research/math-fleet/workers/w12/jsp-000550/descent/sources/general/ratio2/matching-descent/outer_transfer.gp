ssraw=polresultant(subst(outer6,x,y),subst(outer6,x,x-y),y)/(64*subst(outer6,x,x/2));
if(!issquare(ssraw,&psums2)||poldegree(psums2)!=15,error("not pair field"));
link2=nfisincl(Jpol,psums2);if(type(link2)!="t_VEC"||#link2!=1,error("not unique pair isomorphism"));
op=Mod(y,subst(outer6,x,y));oqu=outer6/(x-op);if(poldegree(oqu)!=5,error("cofactor"));
sm=Mod(x+op,oqu);if(subst(psums2,x,sm),error("sum error"));
gj=subst(link2[1],x,sm);if(subst(Jpol,x,gj),error("incorrect source embedding"));
otrans=vector(24,i,norm(subst(lift(Jkn[i]),x,gj)));
print("ORDERED FIELD ",poldegree(oqu)," OUTER TRANSFER ",#otrans);
on=nfinit(subst(outer6,x,y));ors=matrix(0,24);orr=0;
{
forprime(l=7,900,if(poldisc(outer6)%l&&l!=509,
 my(r=polrootsmod(outer6,l));for(k=1,#r,my(rt=r[k],vv=vector(24,i,subst(lift(otrans[i]),y,rt)));if(!vecprod(vv),error("outer nonunit"));my(z=vector(24,i,!issquare(vv[i])),a=matconcat([ors;Mat(z)]));if(matrank(Mod(a,2))>orr,orr++;ors=a;print("OUTERROW ",[l,lift(rt),rowmask(z)])))));
}
print("OUTER LOWER RANK ",orr);
