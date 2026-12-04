En=nfinit(p45);ep=idealprimedec(nf2,2)[1];eun=nfbasistoalg(nf2,ep[2]);eb=idealstar(nf2,idealpow(nf2,ep,13),2);es=idealprimedec(En,2);em=[0,655672,1613868,3170616,8404992,9625876,10018860,11043092];
edata(p)={my(b=idealstar(En,idealpow(En,p,2*p[3]+1),1,2));return([p,nfbasistoalg(En,p[2]),b,select(i->!(b.cyc[i]%2),[1..#b.cyc])]);}
Eds=vector(#es,i,edata(es[i]));
echar(v,d)={my(p=d[1],n=idealval(En,v,p),L=ideallog(En,v/d[2]^n,d[3]));return(n%2+2*rowmask(vector(#d[4],i,L[d[4][i]]%2)))}
eglob=vector(#Eds,j,vector(24,k,echar(Vkn[k],Eds[j])));
egen=vector(#em,h,vector(#Eds,j,my(w=0);for(k=1,24,if(bittest(em[h],k-1),w=bitxor(w,eglob[j][k])));w));
ecompact(v)={my(d=nfalgtobasis(nf2,v),w=valuation(denominator(d),2),c=2^w*d);return(nfbasistoalg(nf2,Col(vector(#c,i,lift(Mod(c[i],2^34)))))/2^w);}
eroot(V)={my(n=idealval(nf2,V,ep));if(n%2,return([]));my(A=V/eun^n,u=ideallog(nf2,A,eb),r=1);
 for(i=1,#u,if(u[i]%2,return([]));r*=nfbasistoalg(nf2,eb.gen[i])^(u[i]/2));
 r*=eun^(n/2);
 my(d=idealval(nf2,r^2-V,ep));if(d<13+n,error("insufficient initial root ",[n,d]));
 for(k=1,8,if(d>=n+85,break);r=ecompact((r+V/r)/2);d=idealval(nf2,r^2-V,ep));
 if(d<n+85,error("Newton failure"));r=ecompact(r);return([r,idealval(nf2,r^2-V,ep)]);}
edgeprod(h)={my(v=subst(lift(h),x,rr45),S=trace(v),P=norm(v),Sb=trace(S)-S,Pb=trace(P)-P,c=(P-Pb)^2+(S+Sb)*(S*Pb+Sb*P),u=lift(c));if(poldegree(u,vs45)>0,error("not invariant"));return(polcoef(u,0,vs45));}
etest(inv,t,h)={my(A=if(inv,9-t*theta2,9*t-theta2)/(-18-theta2),err=if(inv,idealval(nf2,theta2,ep),0)-idealval(nf2,-18-theta2,ep)+h*ep[3],out=List(),reg=List(),rat=[1,-1,5,-5,2,-2,10,-10]);
 for(i=1,#rat,my(c=rat[i],V=c*A,n=idealval(nf2,V,ep),ce=ep[3]*valuation(c,2),W=n/2,er=err+ce);
   if(er<=n+2*ep[3],error("uncertain root class in input disk ",[inv,t,h,c,n,er]));
   my(rt=eroot(V));if(!#rt,next);
   my(lim=(min(rt[2],er)-W-ep[3]+3*W)/ep[3],e=edgeprod(rt[1]),poss=[1..#em],safe=List());
   for(j=1,#Eds,my(w=es[j],n0=idealval(En,e,w));if(n0/w[3]+2>=lim,next);listput(safe,j);my(sig=echar(e,Eds[j]));poss=select(k->egen[k][j]==sig,poss));
   listput(reg,[c,lim,#safe]);for(k=1,#poss,listput(out,em[poss[k]])));
 return([Set(Vec(out)),Vec(reg)]);}
print("EDGE2 FIELD ",vector(#es,i,[es[i][3],es[i][4]]));
if(type(edgetests)!="t_VEC",edgetests=[[0,-1/2,30],[0,-16/5,30],[0,0,8],[0,4,8],[1,0,8],[1,2,8]]);
for(k=1,#edgetests,my(z=edgetests[k]);print("EDGE2 ",[z,etest(z[1],z[2],z[3])]));
