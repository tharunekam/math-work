'use strict';
const assert = require('node:assert/strict');

function factorial(n) {
  let product = 1n;
  for (let i = 2; i <= n; i++) product *= BigInt(i);
  return product;
}
function falling(x, length) {
  let product = 1n;
  for (let i = 0; i < length; i++) product *= x - BigInt(i);
  return product;
}
function valuation2(x) {
  let v = 0n;
  while (!(x & 1n)) { v++; x >>= 1n; }
  return v;
}
function oddPart(x) { return x >> valuation2(x); }
function dyadic(x) { x = BigInt(x); return (x & (x-1n)) === 0n; }

function cardinalityRows(n) {
  const rows = [];
  for (let j=5; j<=n-2; j++) {
    const terminal = factorial(j+2);
    const target = falling(BigInt(n+2),j);
    const vTarget = valuation2(terminal);
    const maxOdd = (2n*target) >> vTarget;
    for (let k=7; oddPart(factorial(k))<=maxOdd; k++) {
      if (k===j+2 || !dyadic(Math.min(k+1,j+3)) ||
          (1n<<BigInt(k))<BigInt(j+1)) continue;
      const rhs = (4n*target) << valuation2(factorial(k));
      const allowed = m => (falling(m,k)<<vTarget)<rhs;
      let low=BigInt(k),high=low;
      if (!allowed(low)) continue;
      while (allowed(high)) high*=2n;
      while (high-low>1n) {
        const middle=(high+low)>>1n;
        if (allowed(middle)) low=middle;
        else high=middle;
      }
      assert(allowed(low)); assert(!allowed(low+1n));
      rows.push({j,k,b:n-j,maximum:Number(low)});
      assert(BigInt(rows.at(-1).maximum)===low);
    }
  }
  return rows;
}
function enumerate() {
  const orders={},baseLimits={};
  for (let n=5; n<=39; n+=2) {
    const cases=cardinalityRows(n);
    orders[n]={maximum:Math.max(0,...cases.map(row=>row.maximum)),cases};
    for (const {k,b,maximum} of cases) {
      if (maximum<=2001) continue;
      assert.equal(k,7);
      baseLimits[b]=Math.max(baseLimits[b]||0,maximum-k);
    }
  }
  return {orders,baseLimits};
}
module.exports={enumerate,cardinalityRows};
if(require.main===module) {
  const result=enumerate();
  assert.deepEqual(result,require('./recession-cardinality-check.json'));
  console.log(JSON.stringify(result.baseLimits));
}
