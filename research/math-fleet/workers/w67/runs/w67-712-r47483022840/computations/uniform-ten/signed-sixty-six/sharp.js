function verifyWitness(sample){
 function pop(n){let c=0;for(;n;n&=n-1)c++;return c;}
 const set=new Set(sample.ordinary);let holes=0,forks=0,arcs=0;
 for(let i=0;i<10;i++){arcs+=pop(sample.rows[i]);if(sample.rows[i]&(1<<i))throw Error("self arc");for(let j=0;j<i;j++)if((sample.rows[i]&(1<<j))&&(sample.rows[j]&(1<<i)))throw Error("opposite arcs");}
 for(let mask=0;mask<1024;mask++){
  if(pop(mask)===3){let centres=0;for(let bits=mask;bits;bits&=bits-1){const bit=bits&-bits,v=31-Math.clz32(bit),other=mask^bit;if((sample.rows[v]&other)===other)centres++;}
   if(centres>1||(centres&&set.has(mask)))throw Error("ordinary/fork partition");
   if(!centres&&!set.has(mask))holes++;forks+=centres;
  }else if(pop(mask)===4){let edges=0;for(let bits=mask;bits;bits&=bits-1)if(set.has(mask^(bits&-bits)))edges++;if(edges===4)throw Error("ordinary tetrahedron");}
 }
 if(set.size!==66||holes!==0||forks!==54||arcs!==38)throw Error("positive control cardinalities");
 return {vertices:10,ordinary:set.size,holes,forks,arcs};
}
module.exports={verifyWitness};
