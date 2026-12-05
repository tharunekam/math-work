"use strict";
const T = n => n*(n+1n)/2n;
function transform(m) {
  const s=String(m);
  return BigInt(Array.from(s.slice(1),(c,i)=>String(Math.abs(Number(c)-Number(s[i])))).join("") || "0");
}
function isqrt(z) {
  let lo=0n,hi=z+1n;
  while (hi-lo>1n) {
    const x=(lo+hi)/2n;
    if (x*x<=z) lo=x; else hi=x;
  }
  return lo;
}
function index(v) {
  const r=isqrt(8n*v+1n);
  return r*r===8n*v+1n?(r-1n)/2n:null;
}
const phases = [[4,-1,1,0],[4,5,5,1],[8,1,18,0],[8,-5,10,1],[20,1,15,0],[20,-5,35,1]];
function checkCenters() {
  const small=[], candidates=[];
  for(let n=1n;n<=447n;n++) {
    const m=T(n),s=String(m),b=Number(s[0]),c=8*b*10**(s.length%2);
    const r=isqrt(BigInt(c)),v=transform(m),j=index(v);
    if (r*r===BigInt(c) && v<=n && j!==null) small.push([n,m,j,v].map(String));
  }
  for(const [s,t,a,b] of phases) {
    for(let k=3;k<=7;++k) {
      const q=10n**BigInt(k),num=BigInt(s)*q+BigInt(t)-3n;
      if(num%6n) throw Error("nonintegral index");
      const n=num/6n,m=T(n),v=transform(m),expected=BigInt(a)*(q/10n)+BigInt(b);
      if(v!==expected) throw Error("digit formula failed");
      if(index(v)!==null) candidates.push([s,t,k,String(n)]);
    }
  }
  return {small,remaining_phase_hits:candidates,small_index_limit:447,finite_phase_cases:30};
}

console.log(JSON.stringify(checkCenters(), null, 2));
