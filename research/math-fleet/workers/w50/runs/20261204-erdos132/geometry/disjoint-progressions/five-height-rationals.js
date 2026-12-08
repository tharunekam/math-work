/* All positive rational roots in the complete word/coincidence height support. */
'use strict';
const {supports}=require('./five-height-norms.js');
const {grade}=require('./five-height-words.js');
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return Math.abs(a);}
function divisors(x){
 x=Math.abs(x);if(!Number.isSafeInteger(x)||!x)throw Error('rational-root coefficient');
 const out=[];for(let i=1;i*i<=x;i++)if(!(x%i)){out.push(i);if(i*i!==x)out.push(x/i);}return out;
}
function roots(polys){
 const set=new Set();for(const row of polys){let p=row.map(BigInt);while(p.length&&!p[0])p=p.slice(1);if(p.length<2)continue;
  for(const a of divisors(Number(p[0])))for(const b of divisors(Number(p.at(-1)))){
   if(gcd(a,b)!==1)continue;let v=0n,pow=1n;for(let i=p.length-1;i>=0;i--){v=v*BigInt(a)+p[i]*pow;pow*=BigInt(b);}
   if(v===0n)set.add(a+'/'+b);
  }
 }return [...set].map(k=>k.split('/').map(Number)).sort((a,b)=>a[0]*b[1]-a[1]*b[0]);
}
function run(h){const norms=supports(h).polynomials,words=grade(h).supports.map(x=>x.p);return {h,norms:norms.length,words:words.length,rationals:roots([...norms,...words])};}
module.exports={divisors,roots,run};if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(run(h)));
