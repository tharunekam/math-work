/** Replay exact nondivisibility at fixed exponent pairs in the full stage-16 CRT class. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional, least, pow, primary } from "./stripe_720_whole_plane.mjs";
import { prescribedRoots } from "./stripe_720_power_centers.mjs";
import { file, gcd, rosterDigest, fresh, multipliers, centers, originalExteriorMultipliers }
  from "./stripe_720_full_fresh2520.mjs";
import { coupledRows, coupledTargets } from "./stripe_720_coupled_pencils.mjs";

const certificate=file("stripe-720-full-progression-obstruction.json");
const first=file("stripe-720-full-fresh2520.json");
const rawArgs=process.argv.slice(2);
const rectangles=rawArgs.includes("--rectangles");
const args=rawArgs.filter(s=>s!=="--rectangles");
assert.equal(args.length,1,"Pass the authenticated 7,735-row ordinary JSON export.");
const ordinary=JSON.parse(readFileSync(args[0],"utf8"));
assert.equal(ordinary.length,7735);
assert.equal(rosterDigest([...ordinary].sort((a,b)=>a[0]-b[0])),first.ordinary_prefix_sha256);
const nested=file("cell-4011-720-third-mod11.json").stages.slice(0,certificate.stage_count);
const extension=nested.flatMap(stage=>stage.rows);
assert.equal(rosterDigest(extension),certificate.ordinary_extension_sha256);
ordinary.push(...file("stripe-720-cross-cell-134.json").rows,...extension);
assert.equal(ordinary.length,certificate.ordinary);
const exterior=outside.concat(conditional,fresh,coupledRows);
assert.equal(exterior.length,certificate.exterior);
function verifyRectangleBudget(ordinary,exterior,expected) {
  const denominator=2n**64n;
  let ordinaryUpper=0n,exteriorUpper=0n;
  const orders=[],seen=new Set();
  function modPow(a,n,p) {
    if(p<5000000) return pow(a,n,p);
    let b=BigInt(a),k=BigInt(n),v=1n;const P=BigInt(p);
    for(;k;k/=2n){if(k%2n)v=v*b%P;b=b*b%P;}
    return Number(v);
  }
  function checkOrder(p,a,e,fs) {
    assert.equal(modPow(a,e,p),1);
    let remaining=e;
    for(const r of fs){
      if(remaining%r!==0) continue;
      assert.notEqual(modPow(a,e/r,p),1);
      while(remaining%r===0)remaining/=r;
    }
    assert.equal(remaining,1);
  }
  function add(p,u,v,fs) {
    assert(!seen.has(p));seen.add(p);
    if(p<least.length)assert.equal(least[p],p);
    else {
      const stop=Math.floor(Math.sqrt(p));
      assert(stop<least.length);
      for(let j=2;j<=stop;j++) if(least[j]===j) assert.notEqual(p%j,0);
    }
    checkOrder(p,2,u,fs);checkOrder(p,3,v,fs);
    orders.push([p,u,v]);
    const d=BigInt(u)*BigInt(v);
    return (denominator+d-1n)/d;
  }
  for(const [p,e,a,b] of ordinary)
    ordinaryUpper+=add(p,e/gcd(e,a),e/gcd(e,b),primary);
  for(const [q,p,d,h,a,b] of exterior){
    const u=(h/gcd(h,a))*(d===-1?1:q),v=(h/gcd(h,b))*(d===0?1:q);
    exteriorUpper+=add(p,u,v,primary.concat(q));
  }
  orders.sort((a,b)=>a[0]-b[0]);
  assert.equal(orders.length,expected.count);
  assert.equal(rosterDigest(orders),expected.order_sha256);
  assert.deepEqual(orders.slice(0,20),expected.initial);
  assert.equal(String(denominator),expected.scale);
  assert.equal(String(ordinaryUpper),expected.ordinary_upper_numerator);
  assert.equal(String(exteriorUpper),expected.exterior_upper_numerator);
  const total=ordinaryUpper+exteriorUpper;
  assert.equal(String(total),expected.full_upper_numerator);
  const freeN=15n*8n*24n*48n*19n,freeD=16n*9n*25n*49n*20n;
  const h=gcd(freeN,freeD);
  assert.deepEqual([Number(freeN/h),Number(freeD/h)],expected.algebraic_complement);
  const missed=freeN*denominator-freeD*total,full=freeD*denominator,common=gcd(missed,full);
  assert.deepEqual([String(missed/common),String(full/common)],expected.uniform_missed_lower);
  assert(2n*missed>full);
  console.log("All",orders.length,"pairs of multiplicative orders verified. With arbitrary",
      "one-rectangle-per-prime phases and arbitrary power degree, the uncovered share",
      "is at least",expected.uniform_missed_lower.join("/"),"> 1/2.");
}
if(rectangles){
  verifyRectangleBudget(ordinary,exterior,file("stripe-720-registered-rectangle-budget.json"));
} else {
const roots=prescribedRoots(ordinary,exterior);
assert.equal(roots.records.length,certificate.all);
assert.equal(rosterDigest(roots.records),certificate.digest);
assert.equal(createHash("sha256").update(roots.exponent).digest("hex"),certificate.degree_sha256);
assert(BigInt(roots.exponent)>0n);
const originalExterior=new Map(originalExteriorMultipliers(outside,conditional,
  file("stripe-720-conditional-pencils.json"),centers));
for(const [p,m] of multipliers.concat(coupledTargets)){
  assert(!originalExterior.has(p));
  originalExterior.set(p,m);
}
assert.equal(originalExterior.size,certificate.exterior);

for(const [k,l,originalDigest,centeredDigest] of certificate.witnesses){
  assert(k>0 && l>0);
  assert.equal(gcd(k,l),1);
  const F=2n**BigInt(k)*3n**BigInt(l),original=[],centered=[];
  for(const [p,x,m,exteriorTag] of roots.records){
    const P=BigInt(p),orig=exteriorTag?originalExterior.get(p):m;
    assert(orig!==undefined);
    const a=Number((BigInt(orig)*F+1n)%P),b=Number((BigInt(m)*F+1n)%P);
    assert(a>0 && b>0,`Unexpected divisor ${p} at (${k},${l})`);
    original.push([p,a]);
    centered.push([p,b]);
  }
  assert.equal(rosterDigest(original),originalDigest);
  assert.equal(rosterDigest(centered),centeredDigest);
}
const [k,l]=certificate.witnesses[0];
assert.deepEqual([k,l],[9,1]);
assert.equal(2**k*3**l,certificate.F);
assert.equal(certificate.F%3,0);
assert.notEqual(certificate.F%9,0);
console.log("Verified",certificate.witnesses.length,"uncovered positive exponent pairs against",
  certificate.all,"distinct primes in both progressions. First pair (9,1), coefficient",certificate.F);
}
