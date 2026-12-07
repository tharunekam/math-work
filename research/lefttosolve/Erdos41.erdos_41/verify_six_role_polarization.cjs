'use strict';

const assert = require('node:assert/strict');
const sites = [1, 4, 16];
const subsets = Array.from({length: 1 << sites.length}, (_, mask) => mask);
const heads = subsets.flatMap(a => subsets.flatMap(b => subsets.map(c => [a,b,c])));
const permutations = [[0,1,2],[1,2,0],[2,0,1],[0,2,1],[1,0,2],[2,1,0]];
const plus = (mask, bit) => (mask & (1 << bit)) !== 0;
const pop = mask => sites.reduce((acc, _, index) => acc + Number(plus(mask, index)), 0);
const index = triple => 64 * triple[0] + 8 * triple[1] + triple[2];

function hist(roles, sign) {
  const ans = new Map();
  const bounds = roles.map(mask => sites.filter((_, i) => plus(mask, i)));
  for (const a of bounds[0]) for (const b of bounds[1]) for (const c of bounds[2]) {
    const x = (plus(sign, 0) ? -a : a) + (plus(sign, 1) ? -b : b) + (plus(sign, 2) ? -c : c);
    ans.set(x, (ans.get(x) || 0) + 1);
  }
  return ans;
}

function inner(f, g) {
  let ans = 0;
  for (const [value, count] of f) ans += count * (g.get(value) || 0);
  return ans;
}

function polarized(A, B) {
  let total = 4 * pop(A[0] & A[1] & A[2] & B[0] & B[1] & B[2]);
  for (const perm of permutations) {
    total += pop(A[0] & B[perm[0]]) * pop(A[1] & B[perm[1]]) * pop(A[2] & B[perm[2]]);
  }
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
    total -= pop(A[i] & B[j]) * pop(A[(i+1)%3] & A[(i+2)%3] & B[(j+1)%3] & B[(j+2)%3]);
  }
  return total;
}

const counts = heads.map(role => heads.map(other => polarized(role, other)));
const histograms = heads.map(role => Array.from({length: 8}, (_, sign) => hist(role, sign)));
let cases = 0;
for (let i = 0; i < heads.length; i++) for (let j = 0; j < heads.length; j++) {
  const left = heads[i], right = heads[j];
  for (let sign = 0; sign < 8; sign++) {
    const A = left.map((a, k) => plus(sign, k) ? right[k] : a);
    const B = right.map((b, k) => plus(sign, k) ? left[k] : b);
    assert.equal(inner(histograms[i][sign], histograms[j][sign]), counts[index(A)][index(B)]);
    cases++;
  }
}
console.log(JSON.stringify({sites, sixRoleProducts: heads.length ** 2, signedCollisionIdentities: cases}, null, 2));
