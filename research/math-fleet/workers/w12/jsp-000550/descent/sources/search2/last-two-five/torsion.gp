f=9*aa^2*x^6+16*aa*bb*x^5-50*aa*bb*x^3+16*aa*bb*x+9*bb^2;
forprime(p=7,47,g=f*Mod(1,p);if(poldegree(gcd(g,deriv(g)))==0,print("ORDER ",[p,subst(hyperellcharpoly(g),x,1)])));
