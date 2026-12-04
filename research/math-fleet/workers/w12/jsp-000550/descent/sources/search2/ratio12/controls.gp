Y=varhigher("testY",x);
outvec12(z)={my(v=vector(6,i,polcoef(lift(z),i-1)),d=denominator(v));return([d,d*v]);}
control12(t,mask)={
 my(xx=3*t,ab=xx-thetaNext,rep=prod(j=1,dimNext,if(bittest(mask,j-1),repsNext[1+2^(j-1)],1)),y0);
 if(!issquare(subst(polyNext,x,xx),&y0),error("bad point"));
 my(base=concat([-1],sNext));
 for(k=0,255,my(d=prod(i=1,#base,if(bittest(k,i-1),base[i],1)));
  my(rt=nfroots(bnNext,Y^2-ab/(rep*d)));
  if(#rt,if(ab!=rep*d*rt[1]^2,error("bad global membership"));
    print("CONTROL ",[outvec12(t),outvec12(xx),outvec12(y0),mask,d,outvec12(rt[1])]);return(1)));
 error("missing rational class");
}
for(i=1,5,control12([-1,1,-2,2,-1/2][i],[20,11,3,97,99][i]));
galois12();
print("CHECKED");
