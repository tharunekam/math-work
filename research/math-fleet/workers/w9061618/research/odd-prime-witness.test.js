// Enumerate all ordered nontrivial congruence collisions in the indicated odd prime windows.
// Reconstruct the actual signed quotients. Check positivity, divisibility, the integer boxes
// and the stronger overlap, independently of the Lean encoding.
const primes = n => Array.from({length:n-1},(_,i)=>i+2).filter(x=>{
  for(let j=2;j*j<=x;j++) if(x%j===0) return false;
  return true;
});
const ps=primes(89).filter(x=>x!==2);
let collisions=0,positive=0,negative=0,rows=0,old=0,newSize=0,worst=0;
for(const A of [19,31,47,67,89]) for(const B of [11,19,31]) {
  const upper=ps.filter(p=>p<=A),lower=ps.filter(p=>p<=B);
  for(const q of [3,5,7,11,15,21,35,55,105]) for(const r of [3,5,7,11,15,21,35]) {
    const U=Math.floor(A*B/(2*q)),V=Math.floor(A/(2*r));
    const full=4*Math.floor(A*B/q)*Math.floor(A/r)*lower.length;
    const half=2*U*V*lower.length;
    if(8*half>full)throw Error('box cardinality');
    const bits=1;
    if(half*q*r*bits>A*A*B*B)throw Error('weighted row');
    old+=full;newSize+=half;rows++;
    for(const a of upper) for(const c of upper) {
      if(a===c||(c-a)%r!==0) continue;
      for(const b of lower) for(const d of lower) {
        if(b===d||a*b===c*d||(a*b-c*d)%q!==0)continue;
        const u=(a*b-c*d)/(2*q),v=(c-a)/(2*r);
        const z=v>0?u:-u,t=Math.abs(v),w=2*q*z+2*r*t*d;
        if(!Number.isInteger(u)||!Number.isInteger(v)||u===0||t===0||t>V||
          Math.abs(z)>U||w===0||w%a!==0||Math.abs(w)!==a*Math.abs(b-d)||
          2*q>Math.max(a*b,c*d)||2*r>Math.max(a,c))throw Error('lost divisor');
        collisions++; if(v>0)positive++;else negative++;
        worst=Math.max(worst,Math.abs(w));
      }
    }
  }
}
const result={rows,collisions,positive,negative,unreduced_rows_total:old,oriented_rows_total:newSize,max_abs_witness:worst};
if(positive!==negative||!positive)throw Error('sign symmetry');
console.log(JSON.stringify(result));
