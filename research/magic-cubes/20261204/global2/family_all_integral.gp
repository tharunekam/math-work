read("section_functions.gp");
degf(f)=max(poldegree(numerator(f)),poldegree(denominator(f)));
ord(P,d)={my(v=roots(P,d));v[2]/v[1];};
rev(f,d)=simplify(x^d*subst(f,x,1/x));
lone(f)=vecsum(abs(Vec(f)));
away(f)=2*abs(polcoef(f,0))-lone(f);
realmin(a,b,h)={
 my(c=max(away(a),away(b)));if(h>=3&&c>0,return(c));if(h>32,error("failed real-minimum disk"));
 min(realmin(subst(a,x,(x-1)/2),subst(b,x,(x-1)/2),h+1),
     realmin(subst(a,x,(x+1)/2),subst(b,x,(x+1)/2),h+1));
};
pcell(a,b,p)={
 my(e=min(valuation(content(a),p),valuation(content(b),p)));a=a/p^e;b=b/p^e;
 my(g=gcd(Mod(1,p)*a,Mod(1,p)*b),v=polrootsmod(g),mx=0);
 foreach(v,j,my(z=lift(j));mx=max(mx,pcell(subst(a,x,z+p*x),subst(b,x,z+p*x),p)));
 return(e+mx);
};
gauge(f)={
 my(a=numerator(f),b=denominator(f),d=degf(f),c0=gcd(content(a),content(b)));a=a/c0;b=b/c0;
 my(ar=rev(a,d),br=rev(b,d),rs=abs(polresultant(a,b)),lead=gcd(polcoef(a,d),polcoef(b,d)));
 if(lead,rs=lcm(rs,abs(lead)));
 my(F=factor(rs,10000),pd=1);if(!isprime(F[matsize(F)[1],1]),error("large composite resultant factor"));
 for(j=1,matsize(F)[1],my(p=F[j,1],e=max(pcell(a,b,p),pcell(subst(ar,x,p*x),subst(br,x,p*x),p)));pd*=p^e);
 my(cmin=min(realmin(a,b,0),realmin(ar,br,0)),cmax=max(lone(a),lone(b)));
 return([d,cmin/pd,cmax]);
};
bits(g)=[g[1],exponent(g[2]),exponent(g[3])+1];
normbits(f)={my(g=bits(gauge(f)));[3*g[1],3*g[2]-4,3*g[3]+3];};
run(k,n,m,sets)={
 my(G=W(x,-1,x^3-1),base=vector(3,i,roots(mul(G,[k,n,m][i]),x^3-1)),r=base[1][2]/base[1][1],rg=bits(gauge(r)));
 for(ii=1,2,
    my(t0=base[1][1],t1=base[1][2],a=base[ii+1][1],b=base[ii+1][2],d=a^3-t0^3);
    my(P=W(a,-t0,d),Q=W(b,-t1,d),aa=normbits(ord(P,d)),bb=normbits(ord(Q,d)),cc=normbits(ord(add(P,Q),d)),ss=bits(gauge(a/t0)));
    my(ds=(cc[1]-aa[1]-bb[1])/2,err=max(abs(cc[3]-aa[2]-bb[2]),abs(cc[2]-aa[3]-bb[3]))/2);
    my(lambda=min(aa[1],bb[1])-abs(ds),elambda=min(aa[2],bb[2])-err,upper=3*(rg[1]+ss[1]),eupper=3*(rg[3]+ss[3])+3);
    my(hcap=(eupper-4*elambda)/(4*lambda-upper));
    print("norm ",[k,n,m,ii]," qP,qQ,q(P+Q),h(s),h(r) ",[aa,bb,cc,ss,rg]," upper intercept ",eupper," lambda intercept ",elambda," candidate m^2+n^2 <4 for log2H >",hcap," i.e. ",1.*2^hcap);
    my(secs=mksections(P,Q,d,sets));
    for(j=1,#sets,my(sg=bits(gauge(secs[j][1]/t0)),cap=(rg[3]-sg[2])/(sg[1]-rg[1]));print("short ",[k,n,m,ii,sets[j]]," z degree/bounds ",sg," cap log2H ",cap," i.e. ",1.*2^cap)); 
 );
};
{
sets=[[1,1],[1,-1],[-1,1],[-1,-1]];
run(-8,1,2,sets);run(9,1,-3,sets);
}
