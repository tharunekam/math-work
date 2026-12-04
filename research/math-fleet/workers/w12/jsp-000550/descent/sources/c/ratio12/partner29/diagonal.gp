outside29=0;
{for(i=1,2,my(s=[aHalf29,datNext[1]][i],fac=idealfactor(pairnf,s));for(j=1,matsize(fac)[1],my(pr=fac[j,1],v=fac[j,2]);if(v<0&&!setsearch(sNext,pr[1]),my(sign=nfhilbert(pairnf,chi29,s,pr));if(sign<0,outside29=bitxor(outside29,1));print("REL OUTSIDE ",[i,pr[1],pr[3],pr[4],v,sign]))));print("REL OFFSET ",outside29);}
relPrime=11;relP=idealprimedec(pairnf,relPrime);
relRows=vector(#relP,i,my(pr=relP[i],u=nfbasistoalg(pairnf,pr[2]),r=nfmodprinit(pairnf,pr));[pr,u,r,ctSqBM(chi29,pr,u,0,r)]);
relOut=List();
relBall(rev,a,h) = {
 my(f=subst(if(rev,recV,Vpair)/de117,x,x+a),d=subst(if(rev,(1-aHalf29*x)*(1-datNext[1]*x),(x-aHalf29)*(x-datNext[1])),x,x+a),ok=1,st=1,row=0);
 for(j=1,#relRows,my(r=relRows[j],pr=r[1],sf=bmStable(f,pr,h));
 if(sf,if(!ctSqBM(polcoef(f,0),pr,r[2],0,r[3]),return()),ok=0);
 if(!r[4],if(bmStable(d,pr,h),if(nfhilbert(pairnf,chi29,polcoef(d,0),pr)<0,row=bitxor(row,1)),st=0)));
 if(st&&(ok||row==outside29||h>=6),listput(relOut,[rev,a,h,row,ok]);return());
 if(h>=8,error("unstable class"));
 for(z=0,relPrime-1,relBall(rev,a+z*relPrime^h,h+1));
}
relBall(0,0,0);relBall(1,0,1);if(outside29||Set(vector(#relOut,i,relOut[i][4]))!=[0],error("unexpected common value"));print("REL COMMON ",[Set(vector(#relOut,i,relOut[i][4])),Vec(relOut)]);
