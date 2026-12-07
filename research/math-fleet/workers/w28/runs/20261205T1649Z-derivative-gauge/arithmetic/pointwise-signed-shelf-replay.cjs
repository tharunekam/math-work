#!/usr/bin/env node
'use strict';
const assert = require('node:assert/strict');
const opts = [[1,4],[2,5],[1,2],[3,5],[3,4]];
const primes = [];
for (let p=2;p<=4096;p++){
  if (primes.every(q=>q*q>p||p%q!==0)) primes.push(p);
}
function sqfree(n) {
  let phi=n, largest=1;
  for (const p of primes){
    if(p>n) break;
    if(n%(p*p)===0) return null;
    if(n%p===0){phi=phi/p*(p-1);largest=p;}
  }
  return {phi,largest};
}
const data={centres:opts.length,seeds:0,edges:0,subunit:0,short:0,long:0,enlargedOnly:0,meshChecks:0};
for(let n=1;n<=512;n++){
 const a=sqfree(n); if(!a)continue;
 data.seeds++;
 for(const [b,c] of opts){
  const num=c*a.phi-b*n;
  if(num<=0)continue;
  // s=c*n/num; q=c*phi/num; w=wn/num. True eligibility p<=t iff w<=s.
  const sn=c*n, qn=c*a.phi;
  for(const p of primes){
   if(p*num>qn+sn)break;
   const wn=p*num-qn;
   if(p<=a.largest||wn<=0)continue;
   const den=c*a.phi*(p-1)-b*n*p;
   assert.equal(den,wn);
   assert.ok(p*sn>=num*p && wn<=sn);
   const t=sn*p/wn,s=sn/num;
   assert.ok(Math.abs(t-s*p/(wn/num))<1e-9*Math.max(1,t));
   assert.ok(t>=p-1e-10&&t>s);
   data.edges++;
   if(wn<num)data.subunit++;
   if(BigInt(wn)**7n<=BigInt(sn)**4n*BigInt(num)**3n)data.short++;else data.long++;
   if(a.largest*num>sn)data.enlargedOnly++;
  }
 }
}
const rho=2.1,a=.7;
let lo=0,hi=1;
for(let k=0;k<65;k++){const m=(lo+hi)/2;if(m>(rho-1)*a**(1+m))hi=m;else lo=m;}
const alpha=(lo+hi)/2;
for(let j=0;j<=10000;j++){
 const h=Math.exp(j/1250),b=1+h;
 const KU=(1+(rho-1)*a*a)*b/2+(1+(rho-1)*a)/4-3*rho/(4*b);
 assert.ok(KU<.995*(h+.25));
 const Kg=(b**(1+alpha)*(1+(rho-1)*a**(1+alpha))-rho)/((1+alpha)*b);
 assert.ok(Math.abs(Kg-(b**alpha-rho/((1+alpha)*b)))<1e-9);
 data.meshChecks++;
}
assert.equal(4*30-17*7,1);
assert.ok(Math.abs(alpha-.617735179928)<1e-10);
assert.equal(data.edges,data.short+data.long);
console.log(JSON.stringify({...data,criticalExponent:Number(alpha.toFixed(12)),shortIntervalTheoremMargin:'1/210'}));
