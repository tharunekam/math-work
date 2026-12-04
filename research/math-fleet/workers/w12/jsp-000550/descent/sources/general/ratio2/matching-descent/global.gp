\\ Run with classes.gp, pair.gp, shared45.gp, outer_fields.gp.
Jpol=m15;Jn=nfinit(Jpol);Jb=bnfinit(Jn,1);Jpr=concat(vector(4,i,idealprimedec(Jn,s0[i])));
Ju=bnfunits(Jb,Jpr);jx=vector(#Ju[1],i,nfbasistoalg(Jn,nffactorback(Jn,Ju[1][i])));
if(#jx!=29,error("J dimension"));
rowmask(v)=sum(i=1,#v,2^(i-1)*v[i]);
{
for(i=1,#jx,
 my(ii=idealhnf(Jn,jx[i]),vv=vector(#Jpr,k,idealval(Jn,ii,Jpr[k])),jj=matid(15));
 for(k=1,#Jpr,if(vv[k],jj=idealmul(Jn,jj,idealpow(Jn,Jpr[k],vv[k]))));
 if(idealhnf(Jn,jj)!=ii,error("outside-S ideal support"));
 print("EXACT UNIT IDEAL ",[i,vv]));
}
Jrows=List();Jrank=0;rrJ=matrix(0,#jx);
{
forprime(l=7,1600,if(!setsearch(s0,l)&&poldisc(Jpol)%l, my(roots=polrootsmod(Jpol,l));
 for(k=1,#roots,my(rx=roots[k],v=vector(#jx,j,subst(lift(jx[j]),x,rx)));
 if(!vecprod(v),error("nonunit at good prime"));
 my(r=vector(#v,j,!issquare(v[j])),m2=matconcat([rrJ;Mat(r)]));
 if(matrank(Mod(m2,2))>Jrank,Jrank++;rrJ=m2;listput(Jrows,[l,lift(rx),rowmask(r)]))));
 if(Jrank==29,break));
}
if(Jrank!=29,error("J basis not established"));print("INDEPENDENCE ",Vec(Jrows));
jnorm=vector(#jx,i,nfeltnorm(Jn,jx[i]));
jnm=matrix(5,#jx,i,j,if(i==1,jnorm[j]<0,valuation(jnorm[j],s0[i-1])%2));
jb=lift(matker(Mod(jnm,2)));if(matsize(jb)!=[29,24],error("norm kernel"));
print("NORM ROWS ",vector(5,i,rowmask(Vec(jnm[i,])))," KERNEL ",vector(24,i,rowmask(jb[,i])));
kold=polcoef(smallfact[1,1],0)+Mod(x,rsmall);
krinv=modreverse(polredbest(matchraw,1)[2]); kred=subst(lift(krinv),x,kold);
if(subst(Jpol,x,kred),error("matching root relative"));
absm45(v)=sum(i=0,2,to45(polcoef(lift(v),i))*zeta45^i);
jemb45=absm45(kred);if(subst(Jpol,x,jemb45),error("matching root absolute"));
V45(u)={my(q=subst(lift(u),x,kred),nr=norm(q)); return(absm45(q/nr));}
Jkn=vector(24,k,prod(i=1,#jx,if(jb[i,k],jx[i],1)));
Vkn=vector(24,k,V45(Jkn[k]));print("LIFTED ",#Vkn," RELATIVE NORM CHECKS ",vecsum(vector(24,k,my(z=subst(lift(Jkn[k]),x,kred));norm(z/norm(z))*norm(z)^2==1)));
