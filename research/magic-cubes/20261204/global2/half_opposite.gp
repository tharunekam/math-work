read("section_functions.gp");
ord(P,d)={my(q=roots(P,d));(q[1]^3+q[2]^3)/d;};
quart(d,w)={
 my(a=numerator(d),b=denominator(d),h=numerator(w),g=denominator(w),t=a+2*b*x);
 my(f=g*(t^4+18*a^2*t^2-27*a^4)-8*h*a*t^3);
 return(f/content(f));
};
rootcube(v)={my(t);if(!ispower(v,3,&t),return([0]));return([1,t]);};
run(k,n,m,sets)={
 my(G=W(y,-1,y^3-1),base=vector(3,i,roots(mul(G,[k,n,m][i]),y^3-1)),qt=vector(2),D=vector(2),flat=concat(base));
 my(t0=base[1][1],t1=base[1][2],bad=1,matched=0,pos=0,common=0);
 for(i=1,#flat,bad*=numerator(flat[i])*denominator(flat[i]);for(j=1,i-1,bad*=numerator(flat[i]-flat[j])));
 bad=bad/gcd(bad,deriv(bad,y));
 for(ii=1,2,
    my(a=base[ii+1][1],b=base[ii+1][2],d=a^3-t0^3,P=W(a,-t0,d),Q=W(b,-t1,d));
    D[ii]=d;qt[ii]=vector(#sets,j,quart(d,ord(add(mul(P,sets[j][1]),mul(Q,sets[j][2])),d)));
 );
 for(i=1,#sets,for(j=1,#sets,
    my(f=qt[1][i],g=qt[2][j],zz=polresultant(f,g,x));
    if(!zz,common++;print("COMMON HALF ",[k,n,m,sets[i],sets[j]]);next);
    my(h=gcd(bad,zz));while(poldegree(h,y)>0,zz=zz/h;h=gcd(bad,zz));
    if(poldegree(zz,y)<=0,next);
    zz=zz/gcd(zz,deriv(zz,y));
    my(v=nfroots(,zz));
    foreach(v,a,
        if(a<=1,next);
        matched++;
        my(ff=subst(f,y,a),gg=subst(g,y,a),hh=gcd(ff,gg));
        if(!hh,print("entire specialization",a);next);
        foreach(nfroots(,hh),t,
           my(zz0=rootcube(t),z1=rootcube(t+subst(D[1],y,a)),z2=rootcube(t+subst(D[2],y,a)));
           if(#zz0<2||#z1<2||#z2<2,next);
           my(all=concat(vector(#flat,c,subst(flat[c],y,a)),[zz0[2],z1[2],z2[2]]));
           all=all/all[1];
           if(vecmin(all)>0&&#Set(all)==9,
              pos++;print("WITNESS ",[k,n,m,sets[i],sets[j],a,all]));
        );
    );
    print("pair ",[k,n,m,sets[i],sets[j]]," residual degree ",poldegree(zz,y)," rational roots ",v);
 ));
 print("done ",[k,n,m]," pairs ",#sets^2," common ",common," rational positive parameter hits ",matched," full witnesses ",pos);
};
{
sets=[[1,0],[0,1],[1,1],[1,-1],[-1,1],[-1,-1]];
run(-8,1,2,sets);run(9,1,-3,sets);
}
