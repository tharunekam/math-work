// Exact integer arithmetic for floor((sqrt(2)-1)V), with no floating roots.
function isqrt(n) {
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const y = (x + n / x) / 2n;
    if (y >= x) return x;
    x = y;
  }
}
function row(v, k) {
  const V = BigInt(v), W = BigInt((k+1).toString(2).length);
  const C = isqrt(2n * V * V) - V;
  return {v, w:Number(W), l:Number(C-W), d:Number(C-5n*W-6n)};
}
function audit(maxK) {
  const runs = [];
  const schedules = [
    ['square', k=>k*k],
    ['square-upper', k=>k*k+k],
    ['triangular', k=>k*(k+1)/2],
    ['triangular-upper', k=>k*(k+3)/2],
    ['alternating-extreme', k=> k%2 ? k*k+k : k*(k+1)/2],
  ];
  for (const [schedule, volume] of schedules) {
    const rows = Array.from({length:maxK+1}, (_,k)=>row(volume(k),k));
    let near=0, far=0, minSlack=Infinity, minSupplyBits=Infinity;
    for (let k=256; k<=maxK; k++) {
      const r=rows[k];
      if (r.l-r.d!==4*r.w+6) throw Error('floor gap');
      // w is the bit length of k+1. Both the row count and the label
      // exponent are bounded by 2^(2w).
      minSupplyBits=Math.min(minSupplyBits,r.l-(r.d+2+4*r.w));
      for (let s=256; s<=k; s++) {
        const t=rows[s];
        if (t.v>r.l+t.l) continue;
        const slack=r.v+r.d-2*(r.l+t.l);
        if (slack<0) throw Error(JSON.stringify({schedule,k,s,slack}));
        minSlack=Math.min(minSlack,slack);
        if (k<=4*s) near++; else far++;
      }
    }
    runs.push({schedule,maxK,near,far,minSlack,minSupplyBits});
  }
  return runs;
}
console.log(JSON.stringify(audit(4096),null,2));
