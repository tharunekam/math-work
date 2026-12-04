\\ Necessary local restrictions on homogeneous root factors up to arbitrary rational local squareclass.
mkctx2(pr)={my(p=pr.p,un=nfbasistoalg(nf2,pr[2]),md);if(p==2,md=idealstar(nf2,idealpow(nf2,pr,2*pr[3]+1),1,2),md=nfmodprinit(nf2,pr));return([pr,un,md,if(p==2,1+#md.cyc,2)]);}
chars2(z,ct)={my(pr=ct[1],v=idealval(nf2,z,pr),un=z/ct[2]^v);return(v%2+if(pr.p==2,2*maskq2(Vec(ideallog(nf2,un,ct[3]))%2),2*!issquare(nfmodpr(nf2,un,ct[3]))));}
def22(t)=if(t%2,1,if(t%4,3,2));
def32(t)=if(t%3,1,0);
scaled2(p,h,t,inverse)={
 my(m=p^h,u=if(inverse,t,1),v=if(inverse,1,t),co4=(v^5-2*u^5)%m,co2=-5*(v^3-2*u^3)%m,co0=4*(v-2*u)%m);
 for(g=0,m-1,if(((co4*g^2+co2)*g^2+co0)%m==0 && if(p==2,def22(g*v)==1+def22(g*u),if(p==3,def32(g*v)==def32(g*u),1)),return(1)));
 return(0)
}
place2(p,h)={
 my(ps=idealprimedec(nf2,p),cts=vector(#ps,i,mkctx2(ps[i])),sh=vector(#ps,i,sum(j=1,i-1,cts[j][4])),m=p^h);
 my(rgen=if(p==2,[-1,2,5],[p,znprimroot(p)]),sigs,ofs,cls,kept=vector(16),nd=0,cell,ref,full,rad,thv,known,sc,ii,cs,albit,clsbit);
 if(p!=2,rgen[2]=lift(rgen[2]));
 sigs=vector(#rgen,k,sum(j=1,#ps,2^sh[j]*chars2(rgen[k],cts[j])));
 ofs=vector(2^#sigs,k,my(z=0);for(j=1,#sigs,if(bittest(k-1,j-1),z=bitxor(z,sigs[j])));z);
 cls=vector(16,k,sum(j=1,#ps,2^sh[j]*chars2(reps2[k],cts[j])));
 for(inv=0,1,for(t=0,m-1,if(inv && t%p,next);if(!scaled2(p,h,t,inv),next);nd++;
  ref=if(inv,9-t*theta2,9*t-theta2);full=0;known=0;
  for(j=1,#ps,thv=if(inv,idealval(nf2,theta2,ps[j]),idealval(nf2,9,ps[j]));
    rad=ps[j].e*h+thv-if(p==2,2*ps[j].e,0);
    if(idealval(nf2,ref,ps[j])<rad,full+=2^sh[j]*(2^cts[j][4]-1);known+=2^sh[j]*chars2(ref,cts[j])));
  for(k=1,16,if(!kept[k],for(j=1,#ofs,if(!bitand(bitxor(bitxor(known,cls[k]),ofs[j]),full),kept[k]=1;break))))));
 return([p,h,nd,select(i->kept[i+1],vector(16,j,j-1))])
}
st2=vector(16,i,i-1);for(j=1,4,my(r=place2(s0[j],[7,4,2,1][j]));st2=setintersect(st2,r[4]);print("LOCAL ",r," JOINT ",st2));
