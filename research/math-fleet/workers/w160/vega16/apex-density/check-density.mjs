// Verify a lower bound for the ordered quadratic density on Vega16.
// Usage: node check-density.mjs [certificate.json]
import fs from 'node:fs';
import assert from 'node:assert/strict';
const certificate=JSON.parse(fs.readFileSync(process.argv[2] ?? new URL('uniform-density.json',import.meta.url),'utf8'));

function adjacent(i,j) {
  if(i>j) return adjacent(j,i);
  if(j<8) return 3<=j-i && j-i<=5;
  if(i<8) return [[8,11],[9,12],[10,13]][i<3?0:i<6?1:2].includes(j);
  const a=i-8,b=j-8;
  if(b<6) return b===a+1 || b-a===5;
  if(b===6) return [0,2,4].includes(a);
  return [1,3,5,6].includes(a);
}
const v=Array.from({length:16},(_,i)=>i);
const patterns=certificate.independent_masks;
assert.equal(new Set(patterns).size,patterns.length);
for (const m of patterns) {
  assert.ok(Number.isInteger(m) && 0<=m && m<65536);
  for (const i of v) for (const j of v) {
    assert.ok(!(m>>i&1) || !(m>>j&1) || !adjacent(i,j));
  }
}
const forms=[...v.map(k=>v.map(i=>+(k===i))),
  ...patterns.map(m=>v.map(i=>2-5*(m>>i&1))),
  ...certificate.signed_square_vectors];
const firstSigned=16+patterns.length;
const triples=certificate.products;
for(const [a,b,t] of triples) {
  assert.ok([a,b,t].every(Number.isSafeInteger) && t>0);
  assert.ok(0<=a && a<forms.length && 0<=b && b<forms.length);
  assert.ok((a<firstSigned && b<firstSigned) || a===b);
}
for(const f of forms) assert.ok(f.length===16 && f.every(Number.isSafeInteger));
const den=2n*BigInt(certificate.scale);
let min=null;
for (const i of v) for (const j of v) {
  let c=den*BigInt(adjacent(i,j));
  for(const [a,b,t] of triples) c-=BigInt(t)*
    (BigInt(forms[a][i])*BigInt(forms[b][j])+BigInt(forms[a][j])*BigInt(forms[b][i]));
  if(min===null || c<min) min=c;
}
assert.equal(min,BigInt(certificate.verified_self_numerator));
assert.equal(den,BigInt(certificate.verified_self_denominator));
assert.ok(9n*min>=2n*den);
console.log(JSON.stringify({coordinates:16,ordered_coefficients:256,terms:triples.length,
  independent_sets:patterns.length,lower:[String(min),String(den)],strictly_above_four_over_25:25n*min>4n*den}));
