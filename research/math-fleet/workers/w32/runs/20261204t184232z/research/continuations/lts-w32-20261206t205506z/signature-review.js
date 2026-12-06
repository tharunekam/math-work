function signatureReview(s){
 const ps=s.primes.map(BigInt),pe=ps.map(p=>p**BigInt(s.e)),roots=ps.map(p=>{for(let r=1n;r<p;r++)if((r*r+1n)%p===0n)return r;throw Error("root")}), A=s.A.map(x=>x.map(BigInt)),B=s.B.map(x=>x.map(BigInt));
 const tags=(z)=>ps.reduce((t,p,i)=>{const q=(z[0]+roots[i]*z[1])%p===0n,r=(z[0]-roots[i]*z[1])%p===0n;if(q===r)throw Error("not exactly one oriented slot");return t|(q?1<<i:0)},0);
 let unitPins=0,pairs=0,slotTests=0,goodB=0,goodPairTests=0,maxGoodFiber=0,erased=0,oppositeValuationTests=0;
 const bx=B.map((z,j)=>{let c=-2n*BigInt(1+Math.floor(j/16));if(z.some(x=>x%c))throw Error("b radial");let t=tags(z.map(x=>x/c)),e=pe.reduce((m,p,i)=>m|(c%p===0n?1<<i:0),0);if(e===0)goodB++;else erased++;return {z,c,t,e}});
 for(let i=0;i<A.length;i++){
  const a=BigInt(2*Math.floor(i/16)+1);if(ps.some(p=>a%p===0n))continue;
  unitPins++;let x=A[i];if(x.some(z=>z%a))throw Error("a radial");const t=tags(x.map(z=>z/a));let counts=new Map();
  for(const y of bx){
   const N=(x[0]-y.z[0])**2n+(x[1]-y.z[1])**2n, observed=pe.reduce((m,p,i)=>m|(N%p!==0n?1<<i:0),0),pred=(t^y.t)&~y.e;
   if(observed!==pred)throw Error("signature");slotTests+=6;pairs++;
   for(let j=0;j<6;j++)if((observed>>j)&1){let q=N,v=y.c;while(v%ps[j]===0n){if(q%ps[j]!==0n)throw Error("valuation too low");q/=ps[j];v/=ps[j]}if(q%ps[j]===0n)throw Error("valuation too high");oppositeValuationTests++}
   if(!y.e){let c=(counts.get(N)||0)+1;counts.set(N,c);maxGoodFiber=Math.max(c,maxGoodFiber);if(c>2)throw Error("fiber");goodPairTests++}
  }
 }
 return {scope:[s.pi,s.e,s.s],unitPins,goodB,erased,pairs,slotTests,oppositeValuationTests,goodPairTests,maxGoodFiber};
}
const fs=require('fs'); for(const path of process.argv.slice(2)) console.log(JSON.stringify(signatureReview(JSON.parse(fs.readFileSync(path,'utf8')))));
