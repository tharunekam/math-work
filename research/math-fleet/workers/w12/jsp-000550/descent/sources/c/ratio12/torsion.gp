f=9*x^6+192*x^5-600*x^3+192*x+1296;
{my(n=vector(3));for(i=1,3,my(p=[7,17,19][i],q=hyperellcharpoly(Mod(1,p)*f));if(poldisc(f)%p==0,error("bad reduction"));n[i]=subst(q,x,1);print("TORSION ",[p,lift(q),n[i]]));if(n!=[143,483,592]||gcd(n[1],n[2])!=1||gcd(n[1],n[3])!=1||gcd(n[2],n[3])!=1,error("torsion gcd"));}
