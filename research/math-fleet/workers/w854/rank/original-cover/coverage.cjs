'use strict';
const assert = require('node:assert/strict');
const giant = 1748116320732n;
const fixed = [[0n,0n],[28006150079n,1217243858n],[204778727327n,8190661670n],
  [555157672301n,21351698638n],[11092009835083n,382482495196n],[30110134441897n,1003670521508n]];
const bigMin = (a,b) => a < b ? a : b;
const bigMax = (a,b) => a > b ? a : b;
const order = (a,b) => a < b ? -1 : a > b ? 1 : 0;
function intervals(k, N, P, upper, anchors, floor) {
  const raw = [];
  for (const [X,M] of anchors) {
    const B = bigMax(0n,(X+P)/k-N);
    const lo = bigMin(M,B)+1n, hi = bigMin(upper,bigMax(M,B));
    if (lo > hi) continue;
    const argument = m => bigMax(0n,k*(m+N)-P);
    if (M<B) {
      assert(argument(hi)<=X && M<lo);
    } else {
      assert(X<argument(lo) && hi<=M);
    }
    raw.push([lo,hi]);
  }
  if (1n<floor) raw.push([1n,bigMin(upper,floor-1n)]);
  const sorted = [...raw].sort((a,b)=>order(a[0],b[0]));
  const union=[];
  for (const [a,b] of sorted) {
    const last=union.at(-1);
    if (!last || last[1]+1n<a) union.push([a,b]);
    else if (last[1]<b) last[1]=b;
  }
  let cursor=1n;
  const residual=[];
  for (const [a,b] of union) {
    if (cursor<a) residual.push([cursor,a-1n]);
    cursor=b+1n;
  }
  if (cursor<=upper) residual.push([cursor,upper]);
  const count=parts=>parts.reduce((n,[a,b])=>n+b-a+1n,0n);
  assert.equal(count(union)+count(residual),upper);
  // Independently partition at all truth-change points of the logical criterion.
  const changes=new Set([1n,upper+1n,bigMin(upper+1n,floor)]);
  for (const [X,M] of anchors) {
    for (const b of [M+1n,bigMax(0n,(X+P)/k-N)+1n]) if (1n<=b && b<=upper+1n) changes.add(b);
  }
  const points=[...changes].sort(order);
  function aligned(m) {
    return floor<=m && anchors.every(([X,M])=>(m<=M)===(k*(m+N)<=X+P));
  }
  let direct=0n;
  for (let i=0;i+1<points.length;i++) {
    const left=points[i],right=points[i+1]-1n;
    assert.equal(aligned(left),aligned(right));
    if (!aligned(left)) direct+=right-left+1n;
  }
  assert.equal(direct,count(union));
  return {covered:direct,residual_pairs:upper-direct,excluded_intervals:union,residual_intervals:residual};
}
function run() {
  const rows=[];
  for(let k=1n;k<=64n;k++) {
    const floor = k<16n?1n:k===16n?1868322n:k===17n?5439831n:k===18n?13035617n:30841311n;
    rows.push({k,anchors:intervals(k,1322164n,20868473n,giant-1n,fixed,1n),
      with_forward:intervals(k,1322164n,20868473n,giant-1n,fixed,floor)});
  }
  const prime=n=>{if(n<2)return false;for(let p=2;p*p<=n;p++)if(n%p===0)return false;return true;};
  const rank=Array(3001).fill(0);for(let n=1;n<rank.length;n++)rank[n]=rank[n-1]+Number(prime(n));
  let controls=0;
  for(const P of [0n,3n,13n,31n]) for(const N of [0n,1n,5n,17n])
    for(let k=1n;k<=9n;k++) for(const U of [3n,17n,35n,71n])
      for(const xs of [[0,3,19],[2,31,89],[4,29,67,150]]) {
        const sample=xs.map(x=>[BigInt(x),BigInt(rank[x])]);
        const s=intervals(k,N,P,U,sample,1n);
        for(let m=1n;m<=U;m++) {
          const arg=bigMax(0n,k*(m+N)-P);
          const eliminated=s.excluded_intervals.some(([a,b])=>a<=m&&m<=b);
          const direct=sample.some(([X,M])=>(m<=M)!==(arg<=X));
          assert.equal(eliminated,direct);
          if(eliminated) {
            const at=Number(arg);
            assert(BigInt(rank[at])<m || m<=BigInt(at===0?0:rank[at-1]));
          }
          controls++;
        }
      }
  return {anchors:fixed,domain:{slope_min:1,slope_max:64,index_min:1,index_max:giant-1n},
    tested_control_pairs:controls,total_pairs:64n*(giant-1n),
    excluded_from_five_and_zero:rows.reduce((n,r)=>n+r.anchors.covered,0n),
    excluded_from_five_zero_and_four_forward:rows.reduce((n,r)=>n+r.with_forward.covered,0n),rows};
}
if(require.main===module) {
  const data=run();
  process.stdout.write(JSON.stringify(data,(_k,v)=>typeof v==='bigint'?Number(v):v,2)+'\n');
}
module.exports={run,intervals};