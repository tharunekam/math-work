read("../global2/section_functions.gp");
twist(d)={
 my(n=numerator(d),q=denominator(d),f=factor(n),h=factor(q),t=pollead(n)/pollead(q));
 for(i=1,matsize(f)[1],t*=(f[i,1]/pollead(f[i,1]))^(f[i,2]%3));
 for(i=1,matsize(h)[1],t*=(h[i,1]/pollead(h[i,1]))^((-h[i,2])%3));
 return(t);
};
run(ids,primes)={
 my(G=W(x,-1,x^3-1),L=vector(3,j,roots(mul(G,ids[j]),x^3-1)[1]),index=0);
 for(i=1,2,for(j=i+1,3,index++;
 my(p=primes[index],F=twist(L[j]^3-L[i]^3),f=F*Mod(1,p),N=poldegree(f),a=ellap(ellinit([0,0,0,0,-432]),p),mult=0,b=[]
 );
 if(N!=poldegree(F)||N%3||poldegree(gcd(f,deriv(f)))||poldegree(gcd(F,deriv(F))),error("bad cover"));if(a%p==0,error("supersingular"));
 for(k=1,2,my(g=k*N/3-1,fp=f^(k*(p-1)/3),M=matrix(g,g,r,c,polcoef(fp,p*r-c)),v=valuation(charpoly(M,'v),'v-Mod(a,p)));mult+=v;b=concat(b,[v]));
 if(mult!=2,error("unexpected multiplicity"));
 print("indices ",ids," pair ",[i,j]," degree ",N," prime ",p," E0 trace ",a," Cartier block multiplicities ",b," rank upper ",mult);
 ));
};
run([-8,1,2],[13,61,19]);run([9,1,-3],[19,37,37]);
