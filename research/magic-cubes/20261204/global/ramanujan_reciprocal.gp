\\ Exact algebraic specializations on the rank-two 1729 K3 family.
rdouble(P,A)={my(l=3*A*P[1]^2/(2*P[2]),R=l^2/A-2*P[1]);return([R,l*(P[1]-R)-P[2]])};
radd(P,Q,A)={my(l=(Q[2]-P[2])/(Q[1]-P[1]),R=l^2/A-P[1]-Q[1]);return([R,l*(P[1]-R)-P[2]])};
rneg(P)=[P[1],-P[2]];
rtranslate(P,Q,i,A)={my(T=P);if(i<0,Q=rneg(Q));for(j=1,abs(i),T=radd(T,Q,A));return(T)};
mulmaps(N)={my(w='w,D=vector(N),a=w^2-1);D[1]=[1,w];for(i=2,N,D[i]=if(i%2==0,rdouble(D[i\2],a),radd(D[i\2],D[(i+1)\2],a)));return(vector(N,i,D[i][2]));};
runequations(N,L)={my(t='t,w='w,a=6*t^2-4*t+4,d=-3*t^2-5*t+5,b=4*t^2-4*t+6,c=5*t^2-5*t-3,k=a^3+d^3,A=-4/k^2,P=[a*d,(a^3-d^3)/k],Q=[b*c,(b^3-c^3)/k],H=mulmaps(N),ngood=0,roots=Set([]),recs=0);if(k!=b^3+c^3,error("wrong seed"));for(z=1,2,my(W=P[2],G=vector(N,m,(1+W^2)*subst(H[m],w,2*W/(1+W^2))));for(j=-L,L,my(V=rtranslate(Q,P,j,A)[2]);for(m=1,N,forstep(s=-1,1,2,my(f=G[m]-2*s*V);if(!f,error("unexpected identity"));my(rr=nfroots(,numerator(f)));recs++;foreach(rr,v,roots=setunion(roots,[v]);if(subst(denominator(W),t,v)==0||subst(denominator(V),t,v)==0||subst(denominator(G[m]),t,v)==0,next);my(wv=subst(W,t,v),vv=s*subst(V,t,v));if(abs(wv)>=1||abs(vv)>=1||abs(2*vv/(1+wv^2))>=1,next);if(vv==wv||vv==-wv,next);ngood++;print("potential positive=",v," orientation ",z," first indices ",j," second ",s*m)))));my(R=P);P=Q;Q=R);print("N=",N," L=",L," equations=",recs," distinct rational parameter roots=",roots," nondegenerate positive lifts=",ngood);};
runequations(8,2)
