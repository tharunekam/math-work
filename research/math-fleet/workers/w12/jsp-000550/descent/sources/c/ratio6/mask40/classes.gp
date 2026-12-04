tsSix=[-1,1,-2,2,-1/2,4/3];
wSix=varhigher("squaretest",x);
rsSix=vector(2^#ratNext,j,prod(i=1,#ratNext,if(bittest(j-1,i-1),ratNext[i],1)));
goodSix=List();
forprime(p=11,227,if(!setsearch(sNext,p),my(ps=idealprimedec(bnNext,p),red=vector(#ps,i,nfmodprinit(bnNext,ps[i])));listput(goodSix,[p,ps,red])));
findMaskSix(t) = {
 my(v=numerator(clead*t),w=denominator(clead*t),b=v-w*thetaNext,live=need);
 for(l=1,#goodSix,my(row=goodSix[l],ps=row[2],red=row[3],bc=vector(#ps,i,nfmodpr(bnNext,b,red[i])));if(sum(i=1,#bc,!bc[i]),next);my(keep=List());
 for(i=1,#live,my(m=live[i],ok=1,scalar=-1);for(j=1,#ps,my(u=bc[j]/nfmodpr(bnNext,repsNext[1+m],red[j]),bit=!issquare(u));
 if(ps[j].f%2,if(scalar<0,scalar=bit,if(scalar!=bit,ok=0;break)),if(bit,ok=0;break)));if(ok,listput(keep,m)));
 live=Vec(keep);if(#live==1,break));if(#live!=1,error("signature ambiguous",[t,live]));
 my(g=b/repsNext[1+live[1]]);
 for(i=1,#rsSix,my(r=nfroots(bnNext,wSix^2-g/rsSix[i]));if(#r,if(r[1]^2*rsSix[i]!=g,error("invalid extraction"));return([live[1],rsSix[i],lift(r[1])])));
 error("no scalar for exact root",t);
}
for(i=1,#tsSix,my(t=tsSix[i],D=9*t^6+96*t^5-300*t^3+96*t+324,z);if(!issquare(D,&z),error("bad preexisting control"));print("DIRECTION ",[t,z,findMaskSix(t)]));

lcSix=vector(#repsNext,i,i-1);
for(i=1,3,my(p=[2,3,5][i]);lcSix=locNext(p,[7,4,2][i],lcSix));
if(lcSix!=[0,3,40,43],error("wrong coarse masks"));
