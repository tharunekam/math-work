default(parisizemax,1000000000);
E=ellinit([0,0,0,-9,-1587600]);
P=[147,1260]; Q=[1875,81180]; R=[88203,26195400];
if(!ellisoncurve(E,P) || !ellisoncurve(E,Q) || !ellisoncurve(E,R), error("invalid input point"));
print("curve_discriminant=",E.disc);
print("conductor=",ellglobalred(E)[1]);
print("torsion=",elltors(E));
r=ellrank(E,3,[P,Q,R]); print("rank_data=",r);
if(r[1]!=3 || r[2]!=3, error("rank not established"));
G=ellsaturation(E,r[4],101);print("saturated_below_101=",G);
B=7;
candidates=List(); integral=List(); count=0;
{
for(i=-B,B,
  T=ellmul(E,G[1],i);
  for(j=-B,B,
    U=elladd(E,T,ellmul(E,G[2],j));
    for(k=-B,B,
      V=elladd(E,U,ellmul(E,G[3],k));count++;
      if(#V!=2,next);
      X=V[1];Y=V[2];
      if(denominator(X)!=1 || denominator(Y)!=1 || Y<=0,next);
      listput(integral,[X,Y,i,j,k]);
      if(X<147 || X%3!=0 || Y%9!=0,next);
      N=X/3-1;s=Y/9;
      if(N*(N+1)*(N+2)!=3*(s*s+19600),error("bad area"));
      listput(candidates,[N,s,i,j,k]);
    )
  )
)
}
print("coefficient_box=",[-B,B]," checked=",count);
print("integral_positive_points_in_box=",vecsort(Vec(integral)));
print("area_candidates_in_box=",vecsort(Vec(candidates)));
quit()
