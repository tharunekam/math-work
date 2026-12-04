\\ Full-square tests in p-adic balls. A positive return permits unresolved
\\ complementary factors; a negative return certifies rejection on the whole ball.
review_accept_ball(tw,pp,firstballs,ex,scale43,mode43) = {
  my(P=idealprimedec(bn,pp),current=List(firstballs),depth=ex,stats=List());
  while(#current,
    my(newballs=List(),bad43=0,good43=0);
    for(k=1,#current,
      my(ch=current[k][1],r=current[k][2]);
      my(v=if(ch,1,scale43*r),w=if(ch,r,1),forms=[ab2(v,w),ab4(v,w)]);
      my(canstop=1,reject=0);
      for(i=1,#P,
        my(e=P[i].e,certifiedHere=0,prec=e*(depth+if(!ch,valuation(scale43,pp),0)));
        for(j=1,2,
          my(zz=forms[j],vzz=idealval(bn,zz,P[i]));
          if(vzz + if(pp==2,2*e,0)<prec,
            if(!nfislocalpower(bn,P[i],zz/tw,2),reject=1;break);
            certifiedHere++));
        if(reject,break);
        if(!certifiedHere,canstop=0));
      if(reject,bad43++;next);
      if(canstop,good43++;next);
      for(d=0,pp-1,listput(newballs,[ch,r+pp^depth*d])));
    listput(stats,[depth,#current,bad43,good43,#newballs]);
    if(good43,return([1,Vec(stats)]));
    current=newballs;depth++;if(depth>30,error("unresolved square test")));
  return([0,Vec(stats)]);
}
F43(x)=x*(x^2-1)*(x^2-4);
directionlist(pp,ex) = {
  my(M=pp^ex,dirs=List());
  for(x=0,M-1,if(gcd(x,pp)==1,for(y=0,M-1,
    if((if(pp==2,y%4==2,y%3==0)) && (3*F43(y)-4*F43(x))%M==0,
      listput(dirs,lift(Mod(y,M)/x))))));
  return(Set(Vec(dirs)));
}
{
my(mm=[0,32780,65650,66669,99425,131180,163936,197633,229394,230413]);
my(d2=directionlist(2,9),d3=directionlist(3,5));print("DIRS ",[2,d2]);print("DIRS ",[3,d3]);
for(j=1,#mm,
  my(m=mm[j],tw=prod(i=1,#ug,if(bittest(m,i-1),ug[i],1)));
  print("FULL2 ",[m,review_accept_ball(tw,2,[[0,0],[0,1],[1,0]],1,1,0)]);
  print("LCM2 ",[m,review_accept_ball(tw,2,vector(#d2,i,[0,d2[i]]),9,27,1)]);
  print("LCM3 ",[m,review_accept_ball(tw,3,vector(#d3,i,[0,d3[i]]),5,27,1)]));
}
