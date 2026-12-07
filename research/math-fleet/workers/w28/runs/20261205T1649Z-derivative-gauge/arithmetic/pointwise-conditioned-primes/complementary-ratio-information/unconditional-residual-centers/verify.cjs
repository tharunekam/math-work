'use strict';
// node verify.cjs. Prefix through 47 plus independent finite tail {53,59}.
const assert=require('node:assert/strict');
function gcd(a,b){return b?gcd(b,a%b):a}
function frac(a,b){const g=gcd(a,b);return (a/g)+'/'+(b/g)}
const first=[11,13,17,19],second=[23,29,31,37,41,43,47];
const den=100000n, lo=45010n, hi=45030n;
const tuples=[];
for(const p of first)for(const q of second){
 const a=BigInt((p-1)*(q-1)),b=BigInt(2*p*q);
 if(den*a>=lo*b&&den*a<hi*b)tuples.push([p,q]);
}
assert(tuples.length>1);
assert([0,1].every(i=>new Set(tuples.map(t=>t[i])).size===tuples.length));
const ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59],D=ps.reduce((v,p)=>v*BigInt(p),1n);
const patterns=new Map(tuples.map(([p,q])=>[[2,p,q].join(','),0n]));
const marginal=new Map();let U=0n,S=0n,total=0n;
for(let m=0;m<1<<ps.length;m++){
 let a=1n,b=1n,w=1n;const prefix=[];let tail=false;
 for(let i=0;i<ps.length;i++){const p=BigInt(ps[i]);
  if((m>>i)&1){a*=p-1n;b*=p;if(p<=47n)prefix.push(ps[i]);else tail=true}
  else w*=p-1n;
 }
 total+=w;
 if(47n*den*a<(47n*hi-den)*b||den*a>hi*b)continue;
 U+=w;const key=prefix.join(',');
 marginal.set(key,(marginal.get(key)||0n)+w);
 if(patterns.has(key)&&!tail){assert(den*a>=lo*b&&den*a<hi*b);S+=w;patterns.set(key,patterns.get(key)+w)}
}
assert.equal(total,D);assert([...patterns.values()].every(t=>t>0n));assert(S>0n&&S<=U);
for(const [p,w] of patterns)assert(w<=marginal.get(p));
const mmax=[...patterns.values()].reduce((a,b)=>a>b?a:b);
const ans={prefix:47,fullFiniteLawThrough:59,seed:2,innerCell:[frac(lo,den),frac(hi,den)],outerCell:[frac(47n*hi-den,47n*den),frac(hi,den)],tuples,projectionFibers:[1,1],ordinaryWindowMass:frac(U,D),ordinaryTaggedMass:frac(S,D),posteriorTaggedMass:frac(S,U),posteriorMaxTaggedCell:frac(mmax,U),enumeratedFullMasks:1<<ps.length};
console.log(JSON.stringify(ans,null,2));