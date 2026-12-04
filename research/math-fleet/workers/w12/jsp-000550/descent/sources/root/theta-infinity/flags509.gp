p=509;ff=ffgen(ffinit(p,4),'zz);
rootv=polrootsmod(poly2,ff);if(#rootv!=5,error("discriminant root count"));dup=Mod(9*260,p)*ff^0;R=concat([dup,dup],Vec(select(v->v!=dup,rootv)));if(#R!=6,error("bad roots"));
ids=[3];while(#ids<4,my(k=select(j->R[j]==R[ids[#ids]]^p,[3..6]));if(#k!=1,error("cycle"));ids=concat(ids,k));if(#Set(ids)!=4,error("not a four-cycle"));R=concat([dup,dup],vector(4,j,R[ids[j]]));
oa=vector(6,i,1/(18-R[i]));n45=nfinit(p45);prs=idealprimedec(n45,p);mask=13975888;mix=prod(i=1,24,if(bittest(mask,i-1),Vkn[i],1));lam=-(bigroot45+to45(18*polcoef(Vpair,3)+2*18^2))/to45(qtwo[2][2]);
mkflag(w)={my(md=nfmodprinit(n45,w),emb=ffembed(ffgen(nfmodpr(n45,1,md)),ff),red=v->ffmap(emb,nfmodpr(n45,v,md)),u=nfbasistoalg(n45,w[2]),vv=idealval(n45,mix,w));if(vv%2||idealval(n45,u,w)!=1,error("wrong parity/uniformizer"));
my(ch=!issquare(nfmodpr(n45,mix/u^vv,md)),v=vector(5,i,red(to45(polcoef(Vpair,i-1)))),rr=red(lam),H=red(to45(qtwo[2][4])),f4=Polrev(v),flags=List());
for(a=1,3,for(b=a+1,4,for(c=b+1,5,for(d=c+1,6,my(I=[a,b,c,d],Q=prod(i=1,4,x-R[I[i]]));if(Q*pollead(f4)!=f4,next);
for(i=2,4,my(j=I[i],rem=select(k->k!=a&&k!=j,I));if(-H^2*(oa[a]*oa[j]+oa[rem[1]]*oa[rem[2]])==rr,listput(flags,[a,j,rem[1],rem[2]])))))));
if(!#flags,error("no flag",w));return([w.e,w.f,ch,Vec(flags)]);}
F=vector(#prs,i,mkflag(prs[i]));print("LABELS ",F);
test(t,z)={my(out=List(),cset=[1,lift(znprimroot(p))]);
for(bi=1,2,my(c=cset[bi],H=vector(6),s=vector(6,i,c*if(t==p,9,9*t-R[i])*oa[i]),ok=1);
if(!issquare(s[1],&H[1])||H[1]^p!=H[1]||!issquare(s[3],&H[3]),next);H[2]=H[1];for(k=4,6,H[k]=H[k-1]^p);if(sum(k=1,6,H[k]^2!=s[k]),error("wrong h"));for(h=0,1,my(v=H);if(h,for(k=3,6,v[k]=-v[k]));if(30*prod(k=1,6,v[k])!=z*c^3,next);ok=1;for(i=1,#F,my(row=F[i],pass=0);for(j=1,#row[4],my(I=row[4][j],va=prod(a=1,2,prod(b=3,4,v[I[a]]+v[I[b]])));if(!va,error("zero edge"));my(sym=va^((p^row[2]-1)/2));if(sym!=1&&sym!= -1,next);if((sym==-1)==row[3],pass=1;break));if(!pass,ok=0;break));if(ok,listput(out,[c,h]))));
return(Vec(out));}
for(i=1,#cells,my(row=cells[i]);print("LIFT ",[row,test(row[1],row[2])]));
