read("field.gp");
u=readvec("principals.jsonl");sbase=[2,3,5,509];
{my(un=0,pr=0);for(i=1,#u,my(x=u[i],v=Col(x[1]),no=x[2],f=x[3],n=no);if(nfeltnorm(nf,v)!=no,error("incorrect principal norm"));for(j=1,4,n/=sbase[j]^valuation(n,sbase[j]));for(j=1,#f,if(!isprime(f[j][1])||setsearch(sbase,f[j][1])||f[j][2]<1,error("invalid prime"));n/=f[j][1]^f[j][2]);if(n!=1,error("incomplete factorization"));if(!#f,un++;if(poldegree(minpoly(nfbasistoalg(nf,v)))!=6,error("degree-six check")));if(#f==1&&f[1][2]==1,pr++));print([#u,un,pr]);}
