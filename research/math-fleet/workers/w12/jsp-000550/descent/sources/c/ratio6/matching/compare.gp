\\ Evaluate at degree-one flags as a root v of the pair field and a root s of
\\ its cubic factor. The transfer is u(s) times its cubic norm, modulo squares.
reducePair(z,v)=subst(lift(z),y,v);
reduceRelative(z,v)=sum(j=0,2,reducePair(polcoef(lift(z),j),v)*x^j);
shortRel=rnfeltabstorel(rrnf,rShort);
repFlags=vector(#unit6,k,subst(lift(unit6[k]),x,relM));
relativeTags=vector(#older,k,polcoef(tagAll[k],0)+polcoef(tagAll[k],1)*shortRel);
chr6=matrix(0,#unit6+#older);charRows6=List();charTest=0;
{
forprime(p=11,2200,if(setsearch(sP,p)||poldisc(pairpoly)%p==0,next);
 my(keys=polrootsmod(subst(pairpoly,y,x),p));for(k=1,#keys,my(v=keys[k],F=sum(i=0,3,reducePair(polcoef(rr6,i),v)*x^i));if(!poldisc(F),next);
 my(points=polrootsmod(F,p));if(!#points,next);
 my(els,std);
 iferr(els=vector(#repFlags,i,my(a=Mod(reduceRelative(repFlags[i],v),F));lift(a)*norm(a));std=vector(#older,i,reduceRelative(relativeTags[i],v)),err,next);
 for(h=1,#points,my(t=points[h],zz=concat(vector(#els,i,subst(els[i],x,t)),vector(#std,i,subst(std[i],x,t))));if(!vecprod(zz),next);
 charTest++;my(vv=vector(#zz,i,!issquare(zz[i])),N=spanAdd6(chr6,vv));
 if(matsize(N)[1]>matsize(chr6)[1],chr6=N;listput(charRows6,[p,lift(v),lift(t),row6(vv)])))));
}
print("JOINT CHARACTERS ",[matsize(chr6)[1],Vec(charRows6)]);print("JOINT CHARACTER SAMPLES ",charTest);
