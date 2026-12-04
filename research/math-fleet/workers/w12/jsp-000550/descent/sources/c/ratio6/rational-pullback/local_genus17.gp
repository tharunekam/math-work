fieldNext(1,6);bPtr=repsNext[4];allPlaces=List();missingPlaces=List();
genus17witness(p)={
 my(ps=idealprimedec(bnNext,p),mr=vector(#ps,i,nfmodprinit(bnNext,ps[i])),b=vector(#ps,i,nfmodpr(bnNext,bPtr,mr[i])),rr=vector(#ps,i,nfmodpr(bnNext,thetaNext,mr[i])),nonsq=lift(znprimroot(p)));
 for(t=-1,p-1,my(bits=[1,1]);for(i=1,#ps,my(e=(if(t<0,1,Mod(t,p)-rr[i]))/b[i]);if(!e,next);my(ch=!issquare(e));if(ps[i][4]%2,bits[2-ch]=0,if(ch,bits=[0,0];break)));if(bits[1],return([t,1]));if(bits[2],return([t,nonsq])));return([]);
}
{forprime(p=3,1156,if(setsearch(sNext,p),next);my(w=genus17witness(p));if(!#w,listput(missingPlaces,p),listput(allPlaces,[p,w[1],w[2]])));}
print("ALL FINITE FIELD WITNESSES ",Vec(allPlaces));print("LOCAL OBSTRUCTIONS ",Vec(missingPlaces));
