/** Replay exact nondivisibility at fixed exponent pairs in the full stage-16 CRT class. */
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { prescribedRoots } from "./stripe_720_power_centers.mjs";
import { file, gcd, rosterDigest, fresh, multipliers, centers, originalExteriorMultipliers }
  from "./stripe_720_full_fresh2520.mjs";
import { coupledRows, coupledTargets } from "./stripe_720_coupled_pencils.mjs";

const certificate=file("stripe-720-full-progression-obstruction.json");
const first=file("stripe-720-full-fresh2520.json");
const args=process.argv.slice(2);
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
