redpoint(pt,p)=if(denominator(pt[1])%p==0,[0],pt*Mod(1,p));
checkclasses(fam,d,P,coeff)={
  my(allowed=vector(#C,i,[0..7]),oldzero=[0..7],h=0);
  forprime(p=5,199,
    if(d%p==0,next);
    my(E=ellinit([0,0,0,0,coeff*d^2],p),order=ellcard(E));if(order%2,next);
    my(doubles=Set([[0]]));
    for(t=0,p-1,foreach(ellordinate(E,Mod(t,p)),w,
      doubles=setunion(doubles,[lift(ellmul(E,[Mod(t,p),w],2))]);
    ));
    my(pp=vector(3,i,redpoint(P[i],p)),olds=vector(8,n,my(A=[0]);for(i=1,3,if(bittest(n-1,i-1),A=elladd(E,A,pp[i])));A));
    oldzero=select(n->setsearch(doubles,lift(olds[n+1])),oldzero);
    for(k=1,#C,
      my(R=C[k][1],xy=C[k][2],S=0);
      for(t=0,p-1,
        my(b=subst(R,x,Mod(t,p)),v);
        if(b==0||!issquare(b,&v),next);
        S=subst(subst(xy,x,Mod(t,p)),y,v);if(!ellisoncurve(E,S),error("incorrect cover map"));
        break;
      );
      if(S==0,next);
      allowed[k]=select(n->setsearch(doubles,lift(ellsub(E,S,olds[n+1]))),allowed[k]);
    );
    h++;
  );
  print("fiber ",fam," internal old combinations mapping to zero mod2 ",oldzero," possible 2-cover masks for original 3 points ",allowed);
};
