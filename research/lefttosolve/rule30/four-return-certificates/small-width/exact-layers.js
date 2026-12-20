'use strict';
const crypto = require('node:crypto');
const hash = data => crypto.createHash('sha256').update(data).digest('hex');
const results = [];
for (let width=1; width<=4; ++width) {
  const n=1<<width, mask=n-1;
  const start=String.fromCharCode(...Array.from({length:n},(_,x)=>x));
  // Boundary choices (p,q) = (0,0), (1,0), (0,1).
  // The last choice also represents (1,1).
  const forward = [0,1,2].map(k=>Array.from({length:n},(_,x)=>{
    let a=x*4+k;
    return (x^(a|(a>>>1)))&mask;
  }));
  let layer=new Set([start]);
  const seen = new Map(), counts=[], digests=[];
  for (let t=0;;++t) {
    const keys=[...layer].sort();
    const digest=hash(Buffer.from(keys.join(''),'latin1'));
    counts.push(keys.length); digests.push(digest);
    if (seen.has(digest)) {
      const last=seen.get(digest);
      if(last.values.size!==keys.length || !keys.every(k=>last.values.has(k))) throw Error('different layers');
      results.push({width,counts,digests,repeatedTime:t,firstEqualLayer:last.time});break;
    }
    seen.set(digest,{values:layer,time:t});
    const next=new Set();
    for(const a of layer) for(const f of forward)
      next.add(String.fromCharCode(...Array.from(a,c=>f[c.charCodeAt(0)])));
    layer=next;
  }
}
console.log(JSON.stringify(results,null,2));
