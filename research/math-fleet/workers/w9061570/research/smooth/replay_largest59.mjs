import fs from "node:fs";
import assert from "node:assert/strict";
import {checkLargestPrime} from "./largest_prime.mjs";
const r=JSON.parse(fs.readFileSync(new URL("./largest-prime-59.json",import.meta.url)));
assert.equal(r.rows.length,16);
for(let j=0;j<16;j++){
  const p=r.rows[j].original, s=r.rows[j].independent;
  assert.equal(p.e,j+1);
  assert.deepEqual(checkLargestPrime(59,p.e,p.split??5,"euclid"),p);
  assert.deepEqual(checkLargestPrime(59,p.e,p.split??5,"digit"),s);
  for(const k of ["q","e","bound","unconditional","excluded","prefixes","suffixes","whole"])assert.equal(p[k],s[k]);
  assert.equal((p.hits||[]).length,0);
  assert.equal((s.hits||[]).length,0);
}
for(const key of ["prefixes","suffixes","whole"])assert.equal(r.rows.reduce((sum,x)=>sum+(x.original[key]||0),0),r[key]);
console.log(JSON.stringify({q:r.q,prefixes:r.prefixes,suffixes:r.suffixes,whole:r.whole,fixed_points:0}));
