"use strict";
function run() {
  const rows = [];
  for (const p of [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]) {
    const mod = x => ((x % p) + p) % p;
    const key = (x,y,z) => mod(x) + p*mod(y) + p*p*mod(z);
    const t = Array.from({length:p},(_,i)=>[i,mod(i*i),mod(i*i*i)]);
    const fibers = new Uint16Array(p*p*p);
    const collisions = new Uint8Array(p*p*p);
    let directedGaps = 0;
    for (let s=0;s<p;s++) for(let u=0;u<p;u++) if(s!==u) for(let k=1;k<=3;k++) {
      const a=t[s], b=t[u], d=key(k*(a[0]-b[0]),k*(a[1]-b[1]),k*(a[2]-b[2]));
      if(collisions[d]++) throw Error("nonunique scaled gap");
      directedGaps++;
    }
    for (const a of t) for(const b of t) for(const c of t)
      fibers[key(a[0]+2*b[0]-3*c[0],a[1]+2*b[1]-3*c[1],a[2]+2*b[2]-3*c[2])]++;
    const hist = [0,0,0,0,0];
    for(let i=1;i<fibers.length;i++) {
      if(fibers[i]>4)throw Error("nonzero fiber larger than four");
      hist[fibers[i]]++;
    }
    if(fibers[0]!==p)throw Error("zero fiber mismatch");
    rows.push({p,triples:p**3,zero_fiber:fibers[0],nonzero_fiber_histogram_0_to_4:hist,distinct_directed_scaled_gaps:directedGaps});
  }
  return rows;
}
if(typeof module!=="undefined")module.exports={run};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));