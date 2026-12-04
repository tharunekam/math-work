\\ A uniform finite test, without a height bound on the rational pivot or generators.
pointdouble(P,A)={
    my(l=3*A*P[1]^2/(2*P[2]),R=l^2/A-2*P[1]);
    return([R,l*(P[1]-R)-P[2]]);
};
pointadd(P,Q,A)={
    my(l=(Q[2]-P[2])/(Q[1]-P[1]),R=l^2/A-P[1]-Q[1]);
    return([R,l*(P[1]-R)-P[2]]);
};
latmap(maxn)={
    my(A=x^2-1,D=vector(maxn));D[1]=[1,x];
    for(i=2,maxn,
        D[i]=if(i%2==0,pointdouble(D[i\2],A),pointadd(D[i\2],D[(i+1)\2],A))
    );
    return(vector(maxn,i,D[i][2]));
};
checkone(k,n,m)={
    my(Dn=sign(n)*maps[abs(n)],Dm=sign(m)*maps[abs(m)],Dk=maps[k]);
    my(f=(1+Dn)*(1-Dm)-(1-Dk^2));
    if(!f,error("unexpected identity at ",[k,n,m]));
    eq++;
    foreach(nfroots(,numerator(f)),z,
        roots=setunion(roots,[z]);
        if(z<=0||z==1,next);
        if(!ispower((1+z)/(1-z),3),next);
        if(subst(denominator(Dk),x,z)==0||subst(denominator(Dn),x,z)==0||subst(denominator(Dm),x,z)==0,next);
        my(a=subst(Dn,x,z),b=subst(Dm,x,z),c=abs(subst(Dk,x,z)));
        if(c<=0||c>=1||abs(a)>=c||abs(b)>=c,next);
        if(!ispower((1+c)/(1-c),3),error("invalid pivot"));
        print("INTERIOR ",[k,n,m,z,a,b,c]);positive++;
    );
};
main(K)={
    maps=latmap(K^2+3);
    for(k=1,K,
        eq=0;roots=Set([]);positive=0;
        for(n=1,k^2+2,
            if(n==k||n==2*k,next);
            for(m=n+1,k^2+3,
                if(m^2-n^2>2*k^2+5,break);
                if(m==k||m==2*k||m==2*n,next);
                forstep(a=-1,1,2,forstep(b=-1,1,2,checkone(k,a*n,b*m)));
            );
        );
        print("pivot_index=",k," equations=",eq," distinct_rational_roots=",roots," interior=",positive);
    );
};
main(6)
