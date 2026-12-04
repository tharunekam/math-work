P=x^6+10*x^4-10*x^3+4*x+10;
N=nfinit(P);
frompower(obj)=Mod(sum(k=1,#obj[2],obj[2][k]*x^(k-1))/obj[1],P);
thetaR=frompower(basetheta);units=apply(frompower,basepol);
rep=vector(16,k,prod(j=1,13,if(bittest(perclass[k],j-1),units[j],1)));
testprime(p,h,inputs)={
 my(pl=idealprimedec(N,p),em=vector(#pl,j,pl[j].e),un=vector(#pl,j,nfbasistoalg(N,pl[j][2])),
    choices=if(p==2,[-1,2,5],[2,3]),knownCount=Map(),results=List());
 my(rats=vector(2^#choices,i,prod(j=1,#choices,if(bittest(i-1,j-1),choices[j],1))));
 my(star=if(p==2,vector(#pl,j,idealstar(N,idealpow(N,pl[j],2*em[j]+1),1)),vector(#pl,j,nfmodprinit(N,pl[j]))));
 for(i=1,#inputs,
    my(dir=inputs[i],inv=dir[1],t=dir[2],z=if(inv,9-t*thetaR,9*t-thetaR),caught=List());
    my(stable=select(j->idealval(N,z,pl[j])+if(p==2,2*em[j],0)<h*em[j]+idealval(N,if(inv,thetaR,9),pl[j]),vector(#pl,j,j)));
    for(k=1,16,for(s=1,#rats,my(ok=1,q=z/(rep[k]*rats[s]));for(zj=1,#stable,my(j=stable[zj],v=idealval(N,q,pl[j]));
       if(v%2,ok=0;break);
       my(res=q/un[j]^v);
       if(p==2,my(L=ideallog(N,res,star[j]));for(m=1,#L,if(star[j].cyc[m]%2==0 && L[m]%2,ok=0;break)),
          if(!issquare(nfmodpr(N,res,star[j])),ok=0));
       if(!ok,break));
       if(ok,listput(caught,k-1);break)));
    listput(results,[dir,#stable,Vec(caught)]));
 return(Vec(results));
}
print("DYADIC ",testprime(2,7,dirs2));
print("TRIADIC ",testprime(3,4,dirs3));
