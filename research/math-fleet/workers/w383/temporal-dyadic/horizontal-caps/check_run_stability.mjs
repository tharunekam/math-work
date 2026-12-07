// Node 20+. Exhaustive all finite nonempty input words of length up to 16,
// normalized to black endpoints. The complete output is evaluated directly.
import assert from "node:assert/strict";
function analyze(a) {
  let B=0,W=0,D=0,F=0,penalty=0,quad=0;
  for (let i=0;i<a.length;) {
    let b=0,g=0;
    while(i<a.length && a[i]){b++;i++;}
    while(i<a.length && !a[i]){g++;i++;}
    B+=b; W+=g; D+=Math.floor((g+1)**2/4);
    const last=i===a.length;
    const u=last?2:g;
    const f=Math.floor((b+Number(u===1))**2/4);
    const delta=3*f+3*u-4*b;
    assert(8*delta>=(b-3)**2+4*Math.abs(u-2));
    F+=f;penalty+=delta;quad+=(b-3)**2+4*Math.abs(u-2);
  }
  return {B,W,D,F,penalty,quad};
}
let checks=0;
for(let n=1;n<=16;n++)for(let m=1;m<2**n;m+=2) {
  if(m<2**(n-1))continue;
  const a=Array.from({length:n},(_,j)=>(m>>j)&1);
  const b=Array.from({length:n+2},(_,j)=>(a[j-2]||0)^((a[j-1]||0)|(a[j]||0)));
  const p=analyze(a),q=analyze(b);
  assert.equal(p.F,p.W+q.D-p.D);
  assert.equal(p.penalty,10*p.W-4*a.length+6+3*(q.D-p.D));
  checks++;
}
console.log(JSON.stringify({normalizedFiniteRows:checks,largestWidth:16},null,2));
