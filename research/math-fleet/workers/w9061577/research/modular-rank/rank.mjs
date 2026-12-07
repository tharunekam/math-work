function auditDensity(maxN,limit){
 const raw=Array(maxN+1).fill(1n),primes=[],target=[],checkpoints=[],cutoffs=new Set([31,97,199,499,997,1999]);
 let lastNonunique=null;
 for(let p=5;p<=limit;p++){
   let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0)prime=false;if(!prime)continue;primes.push(p);
   const one=new Int32Array(p),two=new Int32Array(p),three=new Int32Array(p),critical=[];
   for(let x=0;x<p;x++){const t=((x*x%p*x-x)%p+p)%p;one[t]++;if((3*x*x-1)%p===0)critical.push(t);}
   for(let u=0;u<p;u++)if(one[u])for(let v=0;v<p;v++)if(one[v])two[(u+v)%p]+=one[u]*one[v];
   for(let u=0;u<p;u++)if(two[u])for(let v=0;v<p;v++)if(one[v])three[(u+v)%p]+=two[u]*one[v];
   if(three.reduce((s,x)=>s+x,0)!==p*p*p)throw Error("convolution mass");
   if(p<=13){
     const direct=new Int32Array(p);
     for(let x=0;x<p;x++)for(let y=0;y<p;y++)for(let z=0;z<p;z++){
       const k=x*x*x-x+y*y*y-y+z*z*z-z;direct[(k%p+p)%p]++;
     }
     if(!direct.every((x,t)=>x===three[t]))throw Error("direct triple mismatch");
   }
   const vals=Array.from(three,BigInt);for(let n=1;n<=maxN;n++)raw[n]*=vals[24*n%p];
   let lower=0,tied=0;for(let v=1;v<=maxN;v++){if(raw[v]<raw[8782])lower++;if(raw[v]===raw[8782])tied++;}
   if(lower||tied!==1)lastNonunique=p;
   if(cutoffs.has(p))checkpoints.push({p,strictlyLower:lower,tied});
   const N=24*8782,t=N%p;
   let sing=0;for(let a of critical)for(let b of critical)for(let c of critical)if((a+b+c)%p===t)sing++;
   target.push([p,three[t],sing]);
 }
 const ranked=Array.from({length:maxN},(_,i)=>i+1).sort((a,b)=>raw[a]<raw[b]?-1:raw[a]>raw[b]?1:a-b);
 const denom=primes.reduce((s,p)=>s*BigInt(p)**2n,1n),t=raw[8782];
 const approximate=Number(t*10n**15n/denom)/1e15;
 return{primes:primes.length,primeLimit:limit,targets:maxN,rank:ranked.indexOf(8782)+1,checkpoints,lastNonunique,rankTies:ranked.filter(n=>raw[n]===t),least:ranked.slice(0,20),numerator:String(t),denominator:String(denom),approximate,targetRows:target};
}
console.log(JSON.stringify(auditDensity(16384,1999),null,2));
