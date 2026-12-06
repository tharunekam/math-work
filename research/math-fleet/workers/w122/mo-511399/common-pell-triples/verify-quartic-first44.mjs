import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { genericCover } from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import { obstructionFor } from './compact-pell-obstructions.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const previous = read('./quartic-effective-fibers.json').fibers.map(({t, certificate}) => ({t, result: certificate}));
const compact = read('./compact-quartic-fibers.json').filter(row => row.t <= 45);
const at39 = read('./quartic39-fibonacci-fibers.json').find(row => row.abc[1] === 1523);
const latest = read('./quartic-final-two.json');
const all = [...previous, ...compact, {t: 39, result: at39}, ...latest].sort((a,b) => a.t-b.t);
assert.equal(all.length, 44);
assert.deepEqual(latest.map(row => row.t), [35,45]);

// By default recompute the two new all-height certificates. --all recomputes every fiber.
const full = process.argv.includes('--all');
let classes = 0;
for (const [index, {t,result}] of all.entries()) {
  assert.equal(t, index+2);
  const T=BigInt(t), B=T*T+2n, C=B**4n-4n*B**3n+5n*B*B-3n*B+1n;
  const abc=[1n,B,C];
  assert.deepEqual(result.abc.map(BigInt), abc);
  const inputs=[B-1n,(T*T-T+1n)**2n-1n,(T*T+T+1n)**2n-1n,(T**3n+T)**2n-2n];
  assert.deepEqual(result.marks.map(([x])=>BigInt(x)), inputs);
  for (const [x,y] of result.marks) {
    assert.equal(BigInt(y)**2n, abc.reduce((v,a)=>v*(1n+a*BigInt(x)),1n));
  }
  if (full || t===35 || t===45) {
    const replay=genericCover(result.abc, row=>obstructionFor(t,row));
    assert.deepEqual(replay, result);
  }
  classes += result.classes.length;
}
assert.equal(classes,376);
console.log('Verified 44 consecutive parameters, 376 square classes, and 176 positive inputs.');
