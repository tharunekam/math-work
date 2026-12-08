function replayPacking(result){
 const {low,high,rows,certificates}=result,known=new Set;
 function trial(n){if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true}
 function power(a,k,n){const mod=BigInt(n),g=BigInt(a);let r=1n;for(const b of k.toString(2)){r=r*r%mod;if(b==="1")r=r*g%mod}return r}
 for(const [n,g,ps] of certificates){if(known.has(n)||!Number.isSafeInteger(n)||n<2)throw Error("duplicate or invalid node");
   if(!g){if(n>10000||ps.length||!trial(n))throw Error("leaf")}
   else {if(g<2||g>=n||!ps.every(p=>known.has(p))||ps.reduce((v,p)=>v*BigInt(p),1n)!==BigInt(n)-1n)throw Error("Lucas predecessor");
     if(power(g,n-1,n)!==1n||[...new Set(ps)].some(q=>power(g,(n-1)/q,n)===1n))throw Error("Lucas order") }known.add(n)}
 const fib=i=>{let x=0,y=1;for(let j=0;j<i;j++)[x,y]=[y,x+y];return x};let cursor=0,maxDistance=0,maxCoordinate=0;const worst=[];
 for(let m=low;m<=high;m++){if(!trial(m))continue;if(rows[cursor]?.[0]!==m)throw Error("prime root coverage "+m);
   const w=rows[cursor++][1],M=BigInt(m),counts=new Map(),pSet=new Set(),sSet=new Set(),tSet=new Set();
   for(const [h,s,t,p] of w){const a=BigInt(fib(s)),b=BigInt(fib(t));if(s<=1||t<=1||sSet.has(s)||tSet.has(t)||pSet.has(p)||!known.has(p)||p%2!==1||(!((a%2n)||(b%2n))))throw Error("coordinate reuse or prime");
     if(BigInt(p)+a+b*b!==M*M+BigInt(h)||BigInt(p)<=((M-1n)**2n)||BigInt(p)>=M*M)throw Error("original equation or strict neighbor constraint");
     sSet.add(s);tSet.add(t);pSet.add(p);counts.set(h,(counts.get(h)||0)+1);let distance=Number(M*M-BigInt(p));if(distance>maxDistance){maxDistance=distance;worst.splice(0,worst.length,m,h,s,t,p)}
     maxCoordinate=Math.max(maxCoordinate,s,t)}
   if(w.length!==8||[2,3,11,27].some(h=>counts.get(h)!==2))throw Error("incorrect four-color packing")}
 if(cursor!==rows.length||cursor!==result.root_count||8*cursor!==result.witnesses||4*cursor!==result.inputs||maxDistance!==result.largest_negative_displacement||maxCoordinate!==result.largest_index)throw Error("summary counts");
 return {low,high,prime_roots:cursor,inputs:cursor*4,witnesses:cursor*8,all_certified_prime_nodes:known.size,largest_used_distance:maxDistance,first_attaining:worst,largest_used_index:maxCoordinate,exit:0}
}
module.exports={replayPacking};
if(require.main===module)console.log(JSON.stringify(replayPacking(JSON.parse(require('node:fs').readFileSync(process.argv[2],'utf8')))));
