// Exact common-core regression and explicit (5,3,7) certificate. Node.js.
const assert = require("node:assert/strict");
const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
const poly=(terms)=>{let a=Array(Math.max(...terms.map(x=>x[0]))+1).fill(0n);for(let [i,v] of terms)a[i]+=BigInt(v);return a};
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const rat=(a,b)=>{let g=gcd(a,b);return[a/g,b/g]};
const add=([a,b],[c,d])=>rat(a*d+c*b,b*d);
const integral=a=>a.reduce((v,c,i)=>add(v,[c,BigInt(i+1)]),[0n,1n]);
const M=poly([[0,1],[9,-1]]),P=poly([[0,1],[9,-2],[15,1]]),G=poly([[0,1],[9,-3],[15,3],[21,-1]]),rest=mul(mul(M,M),M);
const baseline=integral(mul(mul(P,M),rest)),improved=integral(mul(G,rest)),delta=add(improved,[-baseline[0],baseline[1]]);
let cases=0,strict=0;
for(let D=1n;D<=12n;D++)for(let c=0n;c<=D;c++)for(let a=0n;a<=D;a++)for(let b=0n;b<=D;b++)for(let h=0n;h<=D;h++){
 let x=D-c,y=c;let lhs=(x*D**3n+y*a*b*h)*D**2n;
 let rhs=(x*D+y*a)*(x*D+y*b)*(x*D+y*h);
 assert(lhs>=rhs);cases++;if(lhs>rhs)strict++;
}
const result={cases,strict,baseline:baseline.map(String),improved:improved.map(String),delta:delta.map(String),densityBase:rat(210n*baseline[0],343n*baseline[1]).map(String),densityImproved:rat(210n*improved[0],343n*improved[1]).map(String),densityDelta:rat(210n*delta[0],343n*delta[1]).map(String)};
assert.equal(cases,89270);assert.equal(strict,70928);assert(delta[0]>0n);
console.log(JSON.stringify(result,null,2));
