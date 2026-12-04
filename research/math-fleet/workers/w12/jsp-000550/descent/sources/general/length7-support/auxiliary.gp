\\ Each line independently regenerates the auxiliary of degree at most 21.
nJet=22;
ff(x)=x^7-14*x^5+49*x^3-36*x;
fp(x)=7*x^6-70*x^4+147*x^2-36;
pbranch(a,b,c,d)={my(z=d+O(t^nJet),f=b/a*ff(c+t)+O(t^nJet));for(i=1,5,z-=(ff(z)-f)/fp(z));if(valuation(ff(z)-f,t)<nJet,error("jet"));return(z);}
jcoef(z)=vector(7,j,sum(i=j,7,polcoef(ff(u),i,u)*z^(i-j)));
monnorm(p)=vecsum(apply(abs,Vec(p)));
onecell(a,b,c,d,branches)={
 my(z=branches[d+4],jp=jcoef(z),constraints=List());
 for(v=0,6,for(i=nJet-v,nJet-1,listput(constraints,vector(nJet,j,if(i-j+1>=0,polcoef(jp[v+1],i-j+1,t),0)))));
 my(M=Mat(Vec(constraints)~),K=matker(M));if(matsize(M)!=[21,22]||matsize(K)[2]==0,error("matrix"));
 my(best=0,L,bestl);
 for(q=1,matsize(K)[2],
  my(co=K[,q],mul=Polrev(Vec(co),t),cols=vector(7,j,Polrev(vector(nJet,i,polcoef((jp[j]*mul),i-1,t)),t)));
  cols/=content(vector(7,j,content(cols[j])));
  if(denominator(cols)!=1,error("integrality"));
  L=vecsum(apply(monnorm,cols));
  if(!best||L<best,best=L;bestl=cols)
 );
 my(cols=bestl);
 for(j=1,7,if(poldegree(cols[j],t)+j-1>21,error("degree")));
 for(e=-3,3,if(e!=d&&valuation(sum(j=1,7,cols[j]*branches[e+4]^(j-1)),t)<nJet,error("failed branch")));
 my(deg=vecmax(vector(7,j,poldegree(cols[j],t)+j-1)),hc=vector(7,j,if(deg>=j-1,polcoef(cols[j],deg-j+1,t),0)));
 \\ x-c is the first affine coordinate. y/(x-c) = alpha + O(1/x).
 my(den=10^120,lo=sqrtnint(b*den^7\a,7));
 if(lo^7*a>=b*den^7||(lo+1)^7*a<=b*den^7,error("root bracket"));
 my(ma=abs(sum(j=1,7,hc[j]*(lo/den)^(j-1)))-6*3^5*best/den);
 if(ma<=0,error("zero or insufficient lower bracket"));
 print("AUX ",[a,b,c,d,#Str(best),#Str(ceil(1000*3^6*best/ma)),deg]);
}
