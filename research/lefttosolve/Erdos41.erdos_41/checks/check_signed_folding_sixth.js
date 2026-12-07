"use strict";
// Exact third moment of the squared modulus on a cyclic grid, via coefficient orthogonality.
const plus = ([a,b],[c,d]) => [a+c,b+d];
const times = ([a,b],[c,d]) => [a*c-b*d,a*d+b*c];
const norm = ([a,b]) => a*a+b*b;
function tags(m) {
  // Each base-four digit records a multiplicity from 0 to 3, with no carry.
  return Array.from({length:m},(_,j)=>4**j);
}
function cyclicSix(z,tag,M) {
  const coefficients=new Map();
  for(let i=0;i<z.length;i++) for(let j=0;j<z.length;j++) for(let k=0;k<z.length;k++) {
    const s=(tag[i]+tag[j]+tag[k])%M;
    const c=times(times(z[i],z[j]),z[k]);
    coefficients.set(s,plus(coefficients.get(s)||[0n,0n],c));
  }
  return Array.from(coefficients.values()).reduce((total,v)=>total+norm(v),0n);
}
function rhs(z) {
  const g=z.map(norm);
  const s=g.reduce((x,y)=>x+y,0n), t=g.reduce((x,y)=>x+y*y,0n), u=g.reduce((x,y)=>x+y*y*y,0n);
  return 6n*s*s*s-9n*s*t+4n*u;
}
function run(){
  let seed=41;
  const next=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
  let cases=0, extrema=0;
  for(let m=1;m<=11;m++){
    const t=tags(m),M=3*t[m-1]+1,n=BigInt(m);
    const c=6n*n**3n-9n*n**2n+4n*n;
    for(let rep=0;rep<40;rep++){
      const z=Array.from({length:m},()=>[BigInt(next()%23)-11n,BigInt(next()%23)-11n]);
      const reoriented=z.map(([x,y])=>{
        if(next()%3===0)y=-y;
        const unit=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]][next()%4];
        return times([x,y],unit);
      });
      const six=cyclicSix(reoriented,t,M);
      if(six!==rhs(z)) throw new Error('phase cancellation');
      if(n**6n*six<c*norm(z.reduce(plus,[0n,0n]))**3n) throw new Error('lower bound');
      cases++;
    }
    const z=Array.from({length:m},()=>[3n,4n]);
    if(n**6n*cyclicSix(z,t,M)!==c*norm(z.reduce(plus,[0n,0n]))**3n) throw new Error('sharpness');
    extrema++;
  }
  return {arithmetic:"Gaussian integers via BigInt",gridTests:cases,sharpEqualAmplitudeTests:extrema};
}
console.log(JSON.stringify(run(),null,2));
