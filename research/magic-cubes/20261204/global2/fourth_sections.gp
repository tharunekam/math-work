\\ Two known rank-two sections on each opposite gap of a cyclic three-row family.
neg(P)=[P[1],-P[2]];
add(P,Q)={
    if(P==[0],return(Q));if(Q==[0],return(P));
    if(P[1]==Q[1]&&P[2]==-Q[2],return([0]));
    my(l=if(P==Q,3*P[1]^2/(2*P[2]),(Q[2]-P[2])/(Q[1]-P[1])));
    my(x3=l^2-P[1]-Q[1]);return([x3,l*(P[1]-x3)-P[2]]);
};
mul(P,n)={
    if(n<0,return(mul(neg(P),-n)));
    my(V=[0]);while(n,if(n%2,V=add(V,P));n=n\2;if(n,P=add(P,P)));V;
};
W(a,b,d)=[12*d/(a+b),36*d*(a-b)/(a+b)];
roots(P,d)=[(P[2]-36*d)/(6*P[1]),(P[2]+36*d)/(6*P[1])];
mksections(P,Q,d,inds)={
    my(S=vector(#inds));for(i=1,#inds,
        my(c=inds[i],R=add(mul(P,c[1]),mul(Q,c[2])));
        if(R!=[0],S[i]=roots(R,d)););
    S;
};
run(k,n,m,sets)={
    my(G=W(x,-1,x^3-1),base=vector(3,i,roots(mul(G,[k,n,m][i]),x^3-1)));
    my(t0=base[1][1],t1=base[1][2],S=vector(2));
    my(basebad=1,flat=concat(base));
    for(i=1,#flat,
        basebad*=numerator(flat[i])*denominator(flat[i]);
        for(j=1,i-1,basebad*=numerator(flat[i]-flat[j])));
    basebad=basebad/gcd(basebad,deriv(basebad));
    for(i=1,2,
        my(a=base[i+1][1],b=base[i+1][2],d=a^3-t0^3);
        S[i]=mksections(W(a,-t0,d),W(b,-t1,d),d,sets));
    my(Wits=0,pairs=0,rat=0,ident=0,valid=0,numax=0,simple=0);
    for(i=1,#sets,for(j=1,#sets,
        if(!S[1][i]||!S[2][j],next);
        my(f=numerator(S[1][i][1]-S[2][j][1]));pairs++;
        if(f==0,ident++;print("COMMON_SECTION ",[k,n,m,sets[i],sets[j]]);next);
        my(g=gcd(f,basebad));while(poldegree(g)>0,f=f/g;g=gcd(f,basebad));
        if(poldegree(f)<=0,next);
        f=f/gcd(f,deriv(f));numax=max(numax,poldegree(f));
        my(rr=nfroots(,f));
        foreach(rr,z,
            rat++;
            my(fns=concat(flat,[S[1][i][1],S[1][i][2],S[2][j][2]]));
            if(vecmin(vector(#fns,a,abs(subst(denominator(fns[a]),x,z))))==0,next);
            my(ys=vector(#fns,a,subst(fns[a],x,z)));
            if(ys[1]==0,next);ys=ys/ys[1];
            if(vecmin(ys)<=0||#Set(ys)!=9,next);
            valid++;
            if(ys[4]^3-ys[3]^3!=ys[2]^3-1||ys[6]^3-ys[5]^3!=ys[2]^3-1||ys[8]^3-ys[7]^3!=ys[3]^3-1||ys[9]^3-ys[7]^3!=ys[5]^3-1,error("bad full grid"));
            Wits++;print("WITNESS ",[k,n,m,sets[i],sets[j],z,ys]);
        );
    );print("progress ",k," first section ",sets[i]," pairs ",pairs," rational hits ",rat," max degree ",numax));
    print("indices ",[k,n,m]," section pairs ",pairs," generic equalities ",ident," rational hits after base degeneracies ",rat," positive witnesses ",Wits);
};
{
sets=[[1,1],[1,-1],[-1,1],[-1,-1],[2,0],[-2,0],[0,2],[0,-2]];
run(-8,1,2,sets);
run(9,1,-3,sets);
}
