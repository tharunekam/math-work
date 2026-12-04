\\ Two independent copies of the rank-two 1729 K3 family.
pair1(t)=[6*t^2-4*t+4,-3*t^2-5*t+5];
pair2(t)=[4*t^2-4*t+6,5*t^2-5*t-3];
checkgrid(first,second,T,Z,h,sgn)={
    my(a=subst(first[1][1],'t,T),d=subst(first[1][2],'t,T));
    my(b=subst(first[2][1],'t,T),c=subst(first[2][2],'t,T));
    my(u=subst(second[1][h],'z,Z));
    if(min(min(a,d),min(b,c))<=0||#Set([a,d,b,c])!=4||u==0,return([]));
    my(g=a^2*subst(second[2][1],'z,Z)/u);
    my(k=a^2*subst(second[2][2],'z,Z)/u);
    if(sgn<0,my(tmp=g);g=k;k=tmp);
    my(grid=[a*d,b*d,a*c,c*d,d^2,k,a*b,g,a^2]);
    if(vecmin(grid)<=0||#Set(grid)!=9,return([]));
    if(g^3!=b^6-(a*d)^3+(b*c)^3||k^3!=c^6-(a*d)^3+(b*c)^3,error("bad reconstruction"));
    return(grid);
};
solveone(first,second,h,sgn)={
    my(a=first[1][1],d=first[1][2],b=first[2][1],c=first[2][2]);
    my(u=second[1][h],v=second[1][3-h],g=second[2][1],k=second[2][2]);
    my(f=a^2*v-d^2*u,e=a^6*(g^3-k^3)-sgn*u^3*(a^3+d^3)*(b^3-c^3));
    my(r=polresultant(f,e,'z));
    if(r==0,error("unexpected whole component"));
    foreach(nfroots(,r),T,
        my(ff=subst(f,'t,T));
        if(ff==0,error("unexpected degenerate fiber"));
        foreach(nfroots(,ff),Z,
            if(subst(subst(e,'t,T),'z,Z)!=0,next);
            jp=setunion(jp,[[T,Z]]);
            my(grid=checkgrid(first,second,T,Z,h,sgn));
            if(#grid,found++;print("positive ",grid));
        );
    );
};
main()={
    my(A=[pair1('t),pair2('t)],B=[pair1('z),pair2('z)]);
    jp=Set([]);found=0;
    for(i=1,2,for(j=1,2,for(h=1,2,forstep(sgn=-1,1,2,
        solveone([A[i],A[3-i]],[B[j],B[3-j]],h,sgn)
    ))));
    print("systems=16 shared components=0 joint rational parameters=",jp," positive grids=",found);
};
main()
