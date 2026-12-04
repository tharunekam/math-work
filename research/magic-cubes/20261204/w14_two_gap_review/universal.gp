d=r^3-1;E=ellinit([0,0,0,0,-432*d^2]);G=[12*(r^2+r+1),36*(r+1)*(r^2+r+1)];nmax=12;
{l(n)=my(T=ellmul(E,G,n));(T[2]-36*d)/(6*T[1]);}
S=concat(vector(nmax,j,-j),vector(nmax,j,j));L=apply(l,S);
{for(i=1,#S,my(N=numerator(L[i]),D=denominator(L[i]));print("coord ",S[i]," n,d degrees ",poldegree(N)," ",poldegree(D)," extreme ",[polcoef(N,valuation(N,r)),pollead(N),polcoef(D,valuation(D,r)),pollead(D)]));}
quit;
