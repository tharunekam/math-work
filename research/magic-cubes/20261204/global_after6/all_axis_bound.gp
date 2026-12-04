read("../global2/section_functions.gp");
H(v)=max(poldegree(numerator(v)),poldegree(denominator(v)));
ord(P,d)={my(pair=roots(P,d));(pair[1]^3+pair[2]^3)/d;};
radpol(p)=p/gcd(p,deriv(p));
support(v)=radpol(numerator(v)*denominator(v));
ram(v)={my(ff=factor(numerator(v)),df=factor(denominator(v)),F=1);for(i=1,matsize(ff)[1],if(ff[i,2]%3,F*=ff[i,1]));for(i=1,matsize(df)[1],if(df[i,2]%3,F*=df[i,1]));return(F);};
twist(v)={my(n=numerator(v),d=denominator(v),f=factor(n),df=factor(d),t=pollead(n)/pollead(d));for(i=1,matsize(f)[1],t*=(f[i,1]/pollead(f[i,1]))^(f[i,2]%3));for(i=1,matsize(df)[1],t*=(df[i,1]/pollead(df[i,1]))^((-df[i,2])%3));return(t);};
probe(D,p)={
 my(F=twist(D),f=F*Mod(1,p),N=poldegree(f),ap=ellap(ellinit([0,0,0,0,-432]),p),mult=0);
 if(N!=poldegree(F)||poldegree(gcd(f,deriv(f)))!=0,return(-1));
 for(t=1,2,my(mx=ceil(t*N/3)-2,fp=f^(t*(p-1)/3),h=mx+1);if(h,my(M=matrix(h,h,i,j,polcoef(fp,p*i-j)));mult+=valuation(charpoly(M,'v),'v-Mod(ap,p))));
 return(mult);
};
run(ids)={
 my(G=W(x,-1,x^3-1),ps=vector(3,j,roots(mul(G,ids[j]),x^3-1)));
 for(i=1,2,for(j=i+1,3,
 my(k=6-i-j,L=vector(3,t,ps[t][1]),U=vector(3,t,ps[t][2]),A=L[i]^3-L[k]^3,B=L[j]^3-L[k]^3,D=L[j]^3-L[i]^3);
 my(Br=lcm(ram(D),lcm(ram(A),ram(B))),bad=lcm(support(A/D),support(B/D)),common=gcd(Br,bad),N=poldegree(Br),sr=poldegree(common),su=poldegree(bad)-sr);
 my(ramInf=0,badInf=0);foreach([A,B,D],v,if((poldegree(numerator(v))-poldegree(denominator(v)))%3,ramInf=1));foreach([A/D,B/D],v,if(poldegree(numerator(v))!=poldegree(denominator(v)),badInf=1));N+=ramInf;sr+=badInf*ramInf;su+=badInf*(1-ramInf);
 my(P=W(L[j],-L[i],D),Q=W(U[j],-U[i],D),a=H(ord(P,D)),b=H(ord(Q,D)),ab=(H(ord(add(P,Q),D))-a-b)/2,ra=H(A/D),maxH=9*(-1+N+su+sr/3)-ra,normcap=floor(maxH/(min(a,b)-abs(ab))));
 print("indices ",ids," descending pair ",[i,j]," N ",N," sr ",sr," su ",su," comparison height ",ra," Gram ",[a,ab;ab,b]," hcap ",maxH," n2cap ",normcap);
 my(F=twist(D));print("F degree ",poldegree(F)," squarefree ",poldegree(gcd(F,deriv(F)))==0);
 forprime(p=7,80,if(p%3==1,my(r=probe(D,p));if(r>=0,print("p ",p," rank upper ",r));if(r==2,break)));
 ));
};
run([-8,1,2]);run([9,1,-3]);
