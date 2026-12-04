monic(P)=P/pollead(P);
addD(P,Q,f)={my(u1=P[1],v1=P[2],u2=Q[1],v2=Q[2],l=gcdext(u1,u2),k=gcdext(l[3],v1+v2),d=k[3],U=divrem(u1*u2,d^2)[1],V=divrem(k[1]*l[1]*u1*v2+k[1]*l[2]*u2*v1+k[2]*(v1*v2+f),d)[1]%U);U=monic(U);while(poldegree(U)>2,U=monic(divrem(f-V^2,U)[1]);V=(-V)%U);V=V%U;if(poldegree((f-V^2)%U)>=0,error("invalid divisor"));[U,V];}
mulD(P,n,f,p)={my(R=[Mod(1,p),Mod(0,p)],T=P);while(n,if(n%2,R=addD(R,T,f));n=n\2;if(n,T=addD(T,T,f)));R;}
ptD(x0,y0,a,p)={my(X=1/(x0-a));[Mod(1,p)*x-X,y0*X^3];}
slope(seed,ij,lim)={my(aa=seed[1][ij[2]]^3-seed[1][ij[1]]^3,bb=seed[1][ij[3]]^3-seed[1][ij[1]]^3,B=4*bb-2*aa,ell=5,found=List());forprime(p=7,lim,if(aa*bb*(aa-bb)%p==0,next);my(f=Mod(1,p)*(x^6+B*x^3+aa^2),roots=polrootsmod(f,p));if(!#roots,next);my(order=subst(hyperellcharpoly(f),x,1));if(valuation(order,ell)!=1,next);my(alpha=roots[1],nf=Mod(1,p)*subst(f,x,alpha+1/x)*x^6);nf=simplify(nf);my(vv=List(),bad=0,id=[Mod(1,p),Mod(0,p)],Base=[Mod(1,p)*x,Mod(-1,p)]);for(i=1,2,my(a=seed[i][ij[1]],b=seed[i][ij[2]],c=seed[i][ij[3]]);if(denominator(a)%p==0||denominator(b)%p==0||denominator(c)%p==0||numerator(c)%p==0,bad=1;break);my(z=Mod(a*b/c,p),w=2*a^3+aa-z^3);if(z==alpha,bad=1;break);my(pt=ptD(z,w,alpha,p),D=addD(pt,Base,nf));if(mulD(D,order,nf,p)!=id,error("wrong order"));listput(vv,mulD(D,order/ell,nf,p)));if(bad,next);if(vv[1]==id,if(vv[2]!=id,listput(found,[p,0,1])),for(j=0,ell-1,if(mulD(vv[1],j,nf,p)==vv[2],listput(found,[p,1,j]))));if(#found>1&&found[1][2..3]!=found[#found][2..3],break));if(#found<2||found[1][2..3]==found[#found][2..3],print("AUDIT ",seed," ",ij," offset ",aa," ",bb," rank rows ",Vec(found)),print("INDEPENDENT ",aa," ",bb," ",found[1]," ",found[#found]));}
slope([[23, 60, 116], [95, 102, 134]],[2, 3, 1],2000);
slope([[32, 135, 183], [129, 166, 202]],[1, 3, 2],2000);
slope([[24, 55, 206], [115/3, 178/3, 619/3]],[1, 3, 2],2000);
slope([[17, 24, 225], [54, 55, 226]],[1, 2, 3],2000);
slope([[17, 24, 225], [54, 55, 226]],[2, 3, 1],2000);
slope([[110, 358, 397], [1033/3, 1321/3, 1402/3]],[1, 2, 3],2000);
slope([[310/3, 1165/3, 1282/3], [510, 575, 594]],[1, 2, 3],2000);
slope([[310/3, 1165/3, 1282/3], [510, 575, 594]],[2, 3, 1],2000);
slope([[294, 343, 566], [840, 847, 908]],[1, 2, 3],2000);
slope([[138, 415, 570], [360, 487, 612]],[2, 3, 1],2000);
slope([[282, 541, 666], [1088, 1125, 1160]],[2, 3, 1],2000);
slope([[141, 582, 730], [528, 699, 811]],[1, 3, 2],2000);
