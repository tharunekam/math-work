\\ PARI/GP 2.17.2. Load ../general/norm43_field.gp before this file.
\\ The five global bad-prime filters leave the following ten masks.
candidates43=[0,32780,65650,66669,99425,131180,163936,197633,229394,230413];
representatives43=vector(#candidates43,i,prod(j=1,#ug,if(bittest(candidates43[i],j-1),ug[j],1)));

\\ A disk t = r mod p^k maps under T = 27t to precision k + v_p(27).
\\ Reject only when a stabilized factor has the wrong local squareclass.
diskkeep43(p,k,r)={
  my(primes=idealprimedec(bn,p),factors=[ab2(27*r,1),ab4(27*r,1)],keep=List());
  for(i=1,#candidates43,
    my(possible=1);
    for(j=1,#primes,
      my(pr=primes[j],e=pr.e,precision=e*(k+valuation(27,p)),margin=if(p==2,2*e,0));
      for(h=1,2,
        my(z=factors[h]);
        if(z && idealval(bn,z,pr)+margin<precision,
          if(!nfislocalpower(bn,pr,z/representatives43[i],2),possible=0))));
    if(possible,listput(keep,candidates43[i])));
  return(Vec(keep));
}

{
  my(two=[32780,65650,197633],three=[0,99425,163936,197633],ans);
  forstep(r=2,14,4,ans=diskkeep43(2,4,r);if(ans!=two,error("2-adic mismatch"));print("DISK ",[2,4,r,ans]));
  ans=diskkeep43(3,1,0);if(ans!=three,error("3-adic mismatch"));print("DISK ",[3,1,0,ans]);
  if(setintersect(two,three)!=[197633],error("unexpected intersection"));
  print("INTERSECTION ",setintersect(two,three));
}
