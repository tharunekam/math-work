'use strict';
const assert = require('node:assert/strict');
const pairs = [[2,3,10,19],[2,5,13,22],[2,7,14,23],[3,5,17,25],[3,7,19,26],[5,7,35,29],[7,11,62,30]];
function rankFloor(p,w) {
  if (p===2) { let k=0; while ((2**k)-1<w) k++; return k; }
  return p>=5 ? Math.min(4,w) : Math.min(3,w);
}
function check(p,q,w) {
  let tested=0, surviving=[];
  const bound=BigInt(w-1)**BigInt(w-1);
  for(let d=0;d<=w-rankFloor(p,w);d++) for(let e=0;e<=w-rankFloor(q,w);e++) {
    if(d+e<=w) continue;
    tested++;
    const prod=BigInt(p)**BigInt(d)*BigInt(q)**BigInt(e);
    if(prod*prod<=bound) surviving.push([d,e]);
  }
  return {tested,surviving};
}
const rows=[];
for(const [p,q,expected,old] of pairs) {
  let count=0;
  for(let w=1;w<expected;w++) {const a=check(p,q,w);count+=a.tested;assert.equal(a.surviving.length,0);}
  const first=check(p,q,expected); assert(first.surviving.length>0);
  rows.push({p,q,excluded_through:expected-1,tested_failed_cut_profiles:count,first_unexcluded_w:expected,first_unexcluded_defects:first.surviving,rank_or_corank_threshold:Math.max(old,expected-1)});
}
// Direct checks of the two high-prime closed-form inequalities.
for(const [p,q,stop] of [[5,7,34],[7,11,61]]) for(let w=9;w<=stop;w++) {
  const lower=BigInt(p)**BigInt(w-4)*BigInt(q)**5n;
  assert(lower*lower>BigInt(w-1)**BigInt(w-1));
}
console.log(JSON.stringify({scope:'scalar cut inequalities only, not a physical census',rows},null,2));
