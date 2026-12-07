/** Count every exterior prime by its nonordinary prime coordinate. */
import assert from "node:assert/strict";
import { outside, conditional, least, oldPeriod, primary, pow } from "./stripe_720_whole_plane.mjs";
import { file, fresh, rosterDigest } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const expected=file("stripe-720-exterior-capacity.json");
const primes=new Set(),counts=new Map();
for(const [q,p,d,h] of outside.concat(conditional,fresh,coupledRows)) {
  assert.equal(least[p],p);
  assert.equal(least[q],q);
  assert(oldPeriod%BigInt(q)!==0n && h%q!==0);
  let low=h;
  for(const f of primary)while(low%f===0)low/=f;
  assert.equal(low,1);
  assert.equal(pow(2,h*q,p),1);
  assert.equal(pow(3,h*q,p),1);
  assert(pow(2,h,p)!==1 || pow(3,h,p)!==1);
  assert(!primes.has(p));primes.add(p);
  counts.set(q,(counts.get(q)||0)+1);
}
const rows=[...counts].sort((a,b)=>a[0]-b[0]);
assert.equal(primes.size,expected.exterior_primes);
assert.equal(rows.length,expected.coordinates);
assert.equal(rosterDigest(rows),expected.coordinate_counts_sha256);
for(const [q,n] of rows)assert(n<q);
const byMargin=[...rows].sort(([q,n],[r,m])=>(q-n)-(r-m)||q-r);
const byRatio=[...rows].sort(([q,n],[r,m])=>m*q-n*r||q-r);
assert.deepEqual(byMargin.slice(0,12),expected.smallest_margins);
assert.deepEqual(byMargin[0],expected.minimum_margin);
assert.deepEqual(byRatio[0],expected.maximum_ratio);
console.log("All",primes.size,"exterior primes verified across",rows.length,
  "independent coordinates. Minimum q minus count =",byMargin[0][0]-byMargin[0][1],
  "at q =",byMargin[0][0],".");
