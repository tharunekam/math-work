read("../ratio2-steinberg-arithmetic/field.gp");
rows=readvec("principals.jsonl"); prset=[2,3,5,509]; gpairs=Map(); points=vector(#rows);
{for(i=1,#rows,
 my(t=rows[i],al=Col(t[1]),ns=nfeltnorm(nf,al),parts=t[3]);points[i]=al;
 if(ns!=t[2]||ns<=0,error("wrong absolute norm"));
 for(j=1,#prset,ns/=prset[j]^valuation(ns,prset[j]));
 for(k=1,#parts,my(p=parts[k][1],h=parts[k][2],v);if(h<1||!isprime(p)||valuation(ns,p)!=h,error("wrong prime power"));ns/=p^h;if(!mapisdefined(gpairs,p,&v),v=List());listput(v,[i,h]);mapput(gpairs,p,v));
 if(ns!=1,error("incomplete norm factorization"));
);}
qall=Vec(gpairs);
{for(k=1,#qall,my(p=qall[k],list=mapget(gpairs,p),dec=idealprimedec(nf,p),vr=vector(#dec,j,List()));
 for(i=1,#list,my(idx=list[i][1],n=list[i][2],sumv=0);for(j=1,#dec,my(v=idealval(nf,points[idx],dec[j]));if(v,listput(vr[j],[idx-1,v]);sumv+=dec[j].f*v));if(sumv!=n,error("divisor degree mismatch")));
 for(j=1,#vr,if(#vr[j],print([p,j,dec[j].f,Vec(vr[j])])));
);}
