function audit(cases){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],mod=(a,p)=>(a%p+p)%p,norm=([a,b])=>a*a+b*b,key=a=>a.join(","),abs=x=>x<0n?-x:x;
 const assert=(v,m)=>{if(!v)throw Error(m)};
 let stats={cases:cases.length,canonicalProgressions:0,perpendicularResidueChecks:0,nonconjugateProgressionPairs:0,equalPerpendicularNonconjugatePairs:0,scalarPairChecks:0,nonconjugateMatches:0,conjugateMatches:0,primeSquareMatches:0};
 for(let c of cases){
  let F=c.factors.map(f=>f.map(BigInt)),ps=F.map(norm),Q=BigInt(c.Q),T=BigInt(c.T),q=1n+T*T,m=2**F.length;
  assert(q%Q===1n,"q residue");
  let U=Array.from({length:m},(_,h)=>F.reduce((u,f,j)=>mul(u,h&(1<<(F.length-1-j))?conj(f):f),[1n,0n]));
  const B=([h,y,sg])=>mul(U[h],[(q-2n)*BigInt(y),q*q+BigInt(sg)*2n*T*BigInt(y)]);
  let records=new Map();
  for(let [h,x,y] of c.witness){
   let b=B(x),b2=B(y),r=mod(BigInt(c.scalarsA[h][0]),Q);
   let k=h+"/"+[key(b),key(b2)].sort().join("/");
   if(records.has(k))continue;
   let E=mul(b,conj(U[h])),E2=mul(b2,conj(U[h]));
   assert(E.every(x=>x%Q===0n)&&E2.every(x=>x%Q===0n),"normalized E");
   let [alpha,beta]=E.map(x=>x/Q),[alpha2,beta2]=E2.map(x=>x/Q);
   assert(alpha===alpha2&&beta+beta2===2n*q*q,"reflection");
   let a=alpha-q*r,v=beta-q*q;
   for(let p of ps){assert(v%p===0n&&mod(a+2n*r,p)===0n&&mod(r*r+1n,p)===0n,"reflection residue");stats.perpendicularResidueChecks++}
   records.set(k,{h,r,a,v,ks:c.scalarsA[h].map(x=>(BigInt(x)-r)/Q)});
  }
  let R=[...records.values()];stats.canonicalProgressions+=R.length;
  for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){
   let a=R[i],b=R[j];if(a.h===b.h)continue;
   let same=1n,diff=1n;for(let p of ps){if(mod(a.r-b.r,p)===0n)same*=p;else diff*=p}
   assert(same*diff===Q,"partition");
   const non=same>1n&&diff>1n;
   let delta=b.v*b.v-a.v*a.v;assert(delta%(Q*Q)===0n,"square factor");
   if(non){stats.nonconjugateProgressionPairs++;if(delta===0n)stats.equalPerpendicularNonconjugatePairs++}
   for(let k of a.ks)for(let l of b.ks){
    stats.scalarPairChecks++;
    let d=q*Q*(k-l)-a.a+b.a,e=q*Q*(k+l)-a.a-b.a;
    assert(d%same===0n&&e%diff===0n,"matching sides");
    assert(ps.every(p=>same%p===0n?e%p!==0n:d%p!==0n),"opposite units");
    let L=(q*Q*k-a.a)**2n+a.v*a.v,L2=(q*Q*l-b.a)**2n+b.v*b.v;
    assert((L===L2)===(d*e===delta),"factor equality");
    if(L===L2){assert(d%(same*same)===0n&&e%(diff*diff)===0n,"prime-square sides");stats.primeSquareMatches++;if(non)stats.nonconjugateMatches++;else stats.conjugateMatches++}
   }
  }
 }
 assert(stats.nonconjugateMatches===0,"old masks nonconjugate match");return stats;
}
const fs=require("node:fs");console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],"utf8")).results),null,2));
