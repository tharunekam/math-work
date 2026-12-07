'use strict';

function makePlanes(stock, packets) {
  const n = 30, unit = 1n << 70n, scale = 100000000n;
  const logBounds = stock.get('./tangent').logBounds;
  const occ = stock.get('./natural-occupancy-21-36.json').find(x => x.n === n);
  const natural = BigInt(occ.naturalPermanent);
  const records = {natural: {n, inner: [0], permanent: String(natural), weights: ['0', ...occ.occupancyNumerators]}};
  function floor(a,b) { return a >= 0n ? a/b : -((-a+b-1n)/b); }
  for (const [key, packet] of Object.entries(packets)) {
    const ref = packet.ref, per = BigInt(ref.permanent), W = Array(n).fill(0n), seen = new Set();
    if (ref.n !== n || packet.n !== n || packet.controls.permanent !== ref.permanent) throw Error('permanent control');
    for (const {row, column, value} of ref.first) {
      if (!(0<=row && row<column && column<n && row+column<=n-1) || seen.has(row*n+column)) throw Error('minor orbit');
      seen.add(row*n+column);
      const lag=column-row, band=ref.inner[lag] ?? lag, mult=row+column===n-1?2:4;
      W[lag] += BigInt(mult*band)*BigInt(value);
    }
    if (seen.size!==225 || W.some((x,i)=>String(x)!==ref.weights[i]) || W.reduce((a,b)=>a+b)!==BigInt(n)*per)
      throw Error('marked-edge weights');
    records[key] = ref;
  }
  return Object.fromEntries(Object.entries(records).map(([key, r])=>{
    const per=BigInt(r.permanent), weights=r.weights.map(BigInt), q=Array.from({length:n},(_,d)=>r.inner[d]??d);
    const base=Number(floor(scale*logBounds(per,natural)[0],unit));
    const cost=weights.map((w,d)=>Array.from({length:n},(_,k)=>k&&d ? Number(floor(scale*w*logBounds(BigInt(k),BigInt(q[d]))[0],unit*per)):0));
    return [key,{base,cost}];
  }));
}
module.exports = {makePlanes};
