R45=-(bigroot45+to45(18*polcoef(Vpair,3)+2*18^2))/to45(qtwo[2][2]);
Oevx(v,z)=subst(lift(v),x,z);
Oevy(v,z)=subst(lift(v),y,z);
Oorbs(ro,p)={my(seen=vector(#ro),os=List());for(i=1,#ro,if(seen[i],next);my(j=i,cy=List());while(!seen[j],seen[j]=1;listput(cy,j);my(ix=select(k->ro[k]==ro[j]^p,[1..#ro]));if(#ix!=1,error("non-Frobenius root"));j=ix[1]);if(j!=i,error("orbit tail"));listput(os,Vec(cy)));return(Vec(os));}
OrbSigs(t)={my(z=if(t==opr,0,9*t-18),baseflag=(t!=opr&&z%opr==0),ss=List());
for(scal=1,2,my(sc=if(scal==1,1,ons),H=vector(6),ok=1,fix=0);
 for(h=1,#oroot,my(cy=oroot[h],i=cy[1],v=if(t==opr,oa[i],(9*t-orr[i])*oa[i])/sc,u);
  if(!issquare(v,&u)||u^(opr^#cy)!=u,ok=0;break);H[i]=u;if(!fix&&u,fix=h);for(j=2,#cy,H[cy[j]]=H[cy[j-1]]^opr));
 if(!ok,next);
 for(m=0,2^#oroot-1,if(fix&&bittest(m,fix-1),next);my(vh=H);for(h=1,#oroot,if(bittest(m,h-1),for(j=1,#oroot[h],my(ii=oroot[h][j]);vh[ii]=-vh[ii])));
  my(su=matrix(6,6,a,b,if(a==b,0,my(u=vh[a]+vh[b]);if(!u,if(!baseflag,error("unexpected zero edge"));u=vh[a]*(oa[a]-oa[b])/2);if(!u,error("zero leading edge"));u)));
  my(sig=0);
  for(j=1,#oflags,my(el=oflags[j],box=el[1],qq=opr^el[2],v=su[box[1],box[3]]*su[box[1],box[4]]*su[box[2],box[3]]*su[box[2],box[4]]);
   my(ch=v^((qq-1)/2));if(ch!=1&&ch!=-1,error("Kummer product not in flag residue field"));if(ch==-1,sig+=2^(j-1)));
  listput(ss,sig)));
return(Set(Vec(ss)))}
fallbackJ(pr,cells)={opr=pr;my(fac=factormod(poly2,opr),d=lcm(Vec(apply(poldegree,fac[,1]))),ff=ffgen(ffinit(opr,d),'z),ws=idealprimedec(En,opr));orr=polrootsmod(poly2,ff);oroot=Oorbs(orr,opr);oa=vector(6,i,1/(18-orr[i]));ons=lift(znprimroot(opr));oflags=List();
for(j=1,#ws,my(w=ws[j],md=nfmodprinit(En,w),ex=ffembed(ffgen(nfmodpr(En,1,md)),ff),re=v->ffmap(ex,nfmodpr(En,v,md)),q=re(to45(qtwo[2][4])),lam=re(R45),vc=vector(5,k,re(to45(polcoef(Vpair,k-1)))),I=select(i->sum(h=0,4,vc[1+h]*orr[i]^h)==0,[1..6]));
 if(#I!=4,error("bad quartet"));my(box=List(),a=I[1]);for(i=2,4,my(b=I[i],J=select(k->k!=a&&k!=b,I));if(-q^2*(oa[a]*oa[b]+oa[J[1]]*oa[J[2]])==lam,listput(box,[a,b,J[1],J[2]])));
 if(#box!=1,error("ambiguous partition"));my(ch=rowmask(vector(24,h,my(v=nfmodpr(En,Vkn[h],md));if(!v,error("nonunit"));!issquare(v))));listput(oflags,[box[1],w[4],ch]));
my(enc=vector(#omasks,k,sum(j=1,#oflags,2^(j-1)*(hammingweight(bitand(omasks[k],oflags[j][3]))%2))),control=[[2,1,0],[1,2,9003468],[-4,1,15016040],[8,7,13975888],[-10,13,6701212]]);
for(k=1,#control,my(c=control[k],t=if(c[2]%opr,lift(c[1]/Mod(c[2],opr)),opr),cl=sum(j=1,#oflags,2^(j-1)*(hammingweight(bitand(c[3],oflags[j][3]))%2)));if(!setsearch(OrbSigs(t),cl),error("control fails ",[opr,t,c[3]])));
my(al=vector(#omasks,k,List()));for(h=1,#cells,my(t=cells[h],s=OrbSigs(t));for(k=1,#omasks,if(setsearch(s,enc[k]),listput(al[k],t))));
print("ORBIT ",[opr,d,#oflags,vector(#omasks,k,[omasks[k],Vec(al[k])])]);}
En=nfinit(p45);
for(h=1,#orbparts,my(q=orbparts[h]);fallbackJ(q[1],q[2]));
