basepol=sum(i=1,#modeldata[2],modeldata[2][i]*x^(i-1));
N=nfinit(basepol);
elt(v)=Mod(sum(i=1,#v[2],v[2][i]*x^(i-1))/v[1],basepol);
thetaC=Mod(-x^2+2*x-1,basepol);
gb=apply(elt,basisdata);
rep=vector(128,k,prod(j=1,7,if(bittest(k-1,j-1),gb[j],1)));
Y=varhigher("sqrtvar",x);
{
my(M=8,s=-15,rt=nfroots(N,Y^2-(9-thetaC)/(s*rep[1+M])));
if(!#rt || 9-thetaC!=s*rep[1+M]*rt[1]^2,error("base twist linkage"));
}
localSquare(z,pr)={
 if(pr.p==2,return(nfislocalpower(N,pr,z,2)));
 my(v=idealval(N,z,pr),pi=nfbasistoalg(N,pr[2]));
 if(v%2,return(0));
 if(idealval(N,pi,pr)!=1,error("bad uniformizer"));
 return(issquare(nfmodpr(N,z/pi^v,nfmodprinit(N,pr))));
}
testprime(p,h,cells)={
 my(pl=idealprimedec(N,p),choices=if(p==2,[-1,2,5],if(p==3,[2,3],[2,5])));
 my(rats=vector(2^#choices,i,prod(j=1,#choices,if(bittest(i-1,j-1),choices[j],1))));
 my(reps=matrix(#rep,#rats,i,j,1/(rep[i]*rats[j])),out=List());
 for(i=1,#cells,
    my(chart=cells[i][1],v=cells[i][2],f=if(chart,3-v*thetaC,3*v-thetaC),slope=if(chart,thetaC,3));
    my(stable=select(pr->idealval(N,f,pr)+if(p==2,2*(pr.e),0)<h*(pr.e)+idealval(N,slope,pr),pl));
    my(admit=List());
    for(k=1,#rep,for(j=1,#rats,
       my(ratio=f*reps[k,j],ok=1);
       for(vv=1,#stable,if(!localSquare(ratio,stable[vv]),ok=0;break));
       if(ok,listput(admit,k-1);break)));
    listput(out,[cells[i],#stable,Vec(admit)]));
 return(Vec(out))
}
print("TWO ",testprime(2,7,cells2));
print("THREE ",testprime(3,4,cells3));
print("FIVE ",testprime(5,2,cells5));
