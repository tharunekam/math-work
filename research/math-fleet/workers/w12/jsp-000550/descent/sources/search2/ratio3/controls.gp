Y=varhigher("testY",x);
outvec(z)={
 my(v=vector(6,i,polcoef(lift(z),i-1)),d=denominator(v));
 return([d,d*v]);
}
checkControl(t,mask,scalar)={
 my(xx=3*t,ab=xx-thetaNext,rep=prod(j=1,dimNext,if(bittest(mask,j-1),repsNext[1+2^(j-1)],1)),y0);
 if(!issquare(subst(polyNext,x,xx),&y0),error("bad rational point"));
 my(roots=nfroots(bnNext,Y^2-ab/(rep*scalar)));
 if(!#roots || ab!=rep*scalar*roots[1]^2,error("wrong rational divisor class"));
 print("CONTROL ",[t,xx,y0,mask,scalar,outvec(roots[1])]);
}
checkControl(-1,4,2);
checkControl(1,26,-15);
checkControl(-2,18,1);
groupWitness();
print("CHECKED");
