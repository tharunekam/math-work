// Exact checks for QuenchedTagFourierPaths.md. Run with node verify_tag_escape.js.
"use strict";
const assert = (h,msg) => { if(!h) throw Error(msg); };
assert(4n**6n*25n**5n<132n**5n,"radical majorant");
assert(14n*3n**6n*25n**5n>157n**5n,"rational gap");
const bins=[];
for(let K=1;K<=5;K++){
  const size=K+1, R=3*K+1, count=new Array(3*K+1).fill(0n);
  for(let x=0;x<size;x++)for(let y=0;y<size;y++)for(let z=0;z<size;z++)count[x+y+z]++;
  const kappa=count.reduce((s,x)=>s+x*x,0n), den=BigInt(size)**6n;
  assert(7n*BigInt(R)*kappa>=8n*den,"gap");
  if(K===1)assert(4n*BigInt(R)*kappa===5n*den,"Boolean balance");
  bins.push({K,R,kappa_numerator:kappa.toString(),kappa_denominator:den.toString()});
}
// Gaussianization polynomial on a hypothetical input with prescribed sixth defect.
// x=|phi|², lower input moments 1,2; expansion must equal 6−e*x³ identically.
for(let h=0n;h<=17n;h++)for(const e of [0n,1n,2n]){
 const q=17n,v=q-h;
 const numerator=(6n-e)*h**3n+18n*v*h**2n+18n*v**2n*h+6n*v**3n;
 assert(numerator===6n*q**3n-e*h**3n,"Gaussian sixth transport");
}
console.log(JSON.stringify({uniform_laws:bins,gaussian_checks:54}));
