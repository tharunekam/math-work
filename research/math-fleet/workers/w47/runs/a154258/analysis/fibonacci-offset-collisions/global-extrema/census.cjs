function globalFiberInput(E,M){
 if(!Number.isInteger(E)||!Number.isInteger(M)||E<10||M<2)throw Error("invalid rectangle or modulus");
 const f=[0n,1n];while(f.length<=2*E+16)f.push(f.at(-1)+f.at(-2));const set=new Set;
 for(let i=2;i<=E;i++)for(let j=2;2*j<=E;j++)if((f[i]|f[j])&1n)set.add(f[i]+f[j]**2n);
 const xs=[...set].sort((a,b)=>a<b?-1:a>b?1:0),maxD=xs.at(-1)-xs[0],axis=new Set;
 for(let i=3;f[i]-f[i-1]<=maxD;i++)for(let j=2;j<i;j++){let d=f[i]-f[j];if(d<=maxD)axis.add(d)}
 for(let i=3;f[i]**2n-f[i-1]**2n<=maxD;i++)for(let j=2;j<i;j++){let d=f[i]**2n-f[j]**2n;if(d<=maxD)axis.add(d)}
 const lo=Uint32Array.from(xs,x=>Number(x&4294967295n)),hi=Uint32Array.from(xs,x=>Number((x>>32n)&4294967295n)),buckets=Array.from({length:M},()=>[]);
 xs.forEach((x,i)=>buckets[Number(x%BigInt(M))].push(i));return {E,M,xs,axis,lo,hi,buckets:buckets.map(b=>Int32Array.from(b))};
}
function globalFiberResidue(input,r,evenNeed=15,oddNeed=16){
 const {E,M,xs,axis,lo,hi,buckets}=input;
 function pairs(cb){for(let a=0;a<M;a++){const A=buckets[a],B=buckets[(a+r)%M];let start=0;for(let z=0;z<A.length;z++){const i=A[z];while(start<B.length&&B[start]<=i)start++;for(let k=start;k<B.length;k++)cb(i,B[k])}}}
 let total=0;for(let a=0;a<M;a++){const A=buckets[a],B=buckets[(a+r)%M];let j=0;for(const i of A){while(j<B.length&&B[j]<=i)j++;total+=B.length-j}}
 let n=128;while(n<total*1.30)n*=2;if(n>=2**31)throw Error("increase partition modulus");const mask=n-1,keysL=new Uint32Array(n),keysH=new Uint32Array(n),counts=new Uint8Array(n);
 const flags=new Map, bloom=new Uint8Array(1<<19);let flagged=0,exactPairs=0;
 function h32(u,v){let z=(Math.imul(u^v,0x9e3779b1)+Math.imul(v,0x85ebca77))>>>0;z=Math.imul(z^(z>>>16),0x21f0aaad);return (z^(z>>>15))>>>0}
 pairs((i,j)=>{const u=(lo[j]-lo[i])>>>0,v=(hi[j]-hi[i]-(lo[j]<lo[i]))>>>0,h=h32(u,v);let sl=h&mask;
  while(counts[sl]&&(keysL[sl]!==u||keysH[sl]!==v))sl=(sl+1)&mask;
  if(!counts[sl]){keysL[sl]=u;keysH[sl]=v}const stop=(u&1)?oddNeed:evenNeed;
  if(counts[sl]<stop){counts[sl]++;if(counts[sl]===stop){let bb=flags.get(v);if(!bb)flags.set(v,bb=new Set);bb.add(u);bloom[h&524287]=1;flagged++}}
 });
 const exact=new Map;
 pairs((i,j)=>{const u=(lo[j]-lo[i])>>>0,v=(hi[j]-hi[i]-(lo[j]<lo[i]))>>>0;if(!bloom[h32(u,v)&524287]||!flags.get(v)?.has(u))return;
  const d=xs[j]-xs[i];if(axis.has(d))return;exactPairs++;exact.set(d,(exact.get(d)||0)+1);
 });
 let exceed=[...exact].filter(([d,k])=>k>=(d&1n?oddNeed:evenNeed)).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([d,k])=>[String(d),k]);
 return {residue:r,modulus:M,exponent_limit:E,shifts:xs.length,pairs:total,flagged_low64:flagged,second_pass_exact_nonaxis_pairs:exactPairs,exceed,evenNeed,oddNeed,exit:0};
}
function simpleExpected(input,evenNeed=15,oddNeed=16){
 const {xs,axis}=input,mp=new Map;for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){let d=xs[j]-xs[i];if(!axis.has(d))mp.set(d,(mp.get(d)||0)+1)}
 return [...mp].filter(([d,k])=>k>=(d&1n?oddNeed:evenNeed)).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([d,k])=>[String(d),k]);
}
if(typeof module!=="undefined")module.exports={globalFiberInput,globalFiberResidue,simpleExpected};
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),args=process.argv.slice(2),E=Number(args[0]||464),M=Number(args[1]||2039),lo=Number(args[2]||0),hi=Number(args[3]||M);
 const full=globalFiberInput(E,M),result=[];if(E===464&&full.xs.length!==94786)throw Error("rectangle");
 for(let r=lo;r<hi;r++)result.push(globalFiberResidue(full,r));const pairs=result.reduce((n,x)=>n+x.pairs,0);
 const receipt={E,M,first:lo,last:hi-1,shifts:full.xs.length,pairs,counterexamples:result.flatMap(x=>x.exceed),results:result,exit:0};
 if(args[4])fs.writeFileSync(args[4],JSON.stringify(receipt)+"\n");else console.log(JSON.stringify(receipt));
}