D=9*x^6+32*x^5-100*x^3+32*x+36;
forprime(p=7,1000,if(p==509,next);my(b=polrootsmod(x^5-2,p));if(!#b,next);my(h=hyperellcharpoly(D*Mod(1,p)),u=Mod(1,3)*h);if(!polisirreducible(u),next);my(a=ffgen(u,'z),m=fforder(a));if(m%2,next);if(lift((a^(m/2)).pol)!=Mod(-1,3),error("not central scalar"));print([p,lift(b[1]),h,m,a^(m/2)]);break);
