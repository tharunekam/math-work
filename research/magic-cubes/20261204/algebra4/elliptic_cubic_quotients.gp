\\ Six rational elliptic models under the two reciprocal involutions for 3367.
default(parisizemax,1024000000);
seed=[2,9,33];ids=[[1,2,3],[1,3,2],[2,3,1]];
{for(j=1,3,
  my(ix=ids[j],a=seed[ix[2]]^3-seed[ix[1]]^3,b=seed[ix[3]]^3-seed[ix[1]]^3,B=4*b-2*a);
  forstep(s=-1,1,2,
    my(h=s*B/a,d=h-2,E=ellminimalmodel(ellinit([0,9,0,-6*d,d^2])),res=ellrank(E,0));
    print("a b B,sign ",[a,b,B,s]," E ",E[1..5]," rank ",res[1..2]," rational torsion ",elltors(E)[1]," conductor ",ellglobalred(E)[1]," bnf ",ellrankinit(E)[3][1].pol);
  );
);}
quit;
