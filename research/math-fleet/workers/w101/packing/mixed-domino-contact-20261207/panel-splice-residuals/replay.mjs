import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { solveProjection } from './projection.mjs';
import { replayProjectionCertificate } from './independent.mjs';
import { findBoundaryMargin } from './boundary-margin.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const rows = read('results.json');
const controls = read('controls.json');
const anchors = new Map();
for (const [mask, side, tiles] of controls) {
  const grid = new Uint8Array(side * side);
  const labels = tiles.map(tile => tile[0]).sort((a,b) => a-b);
  const { margin } = findBoundaryMargin(labels,side);
  let actual = 0n;
  for (const [k,x,y,w,h] of tiles) {
    const bit = 1n << BigInt(k-1);
    assert.equal(actual & bit,0n);
    actual |= bit;
    assert.deepEqual([Math.min(w,h),Math.max(w,h)],[k,k+1]);
    for (const [start,end] of [[x,x+w],[y,y+h]]) {
      assert.ok(start >= 0 && end <= side);
      assert.ok(start === 0 || start >= margin);
      assert.ok(end === side || side-end >= margin);
      if (start === 0 || end === side) assert.ok(k >= margin);
    }
    for (let a=y;a<y+h;a++) for (let b=x;b<x+w;b++) assert.equal(grid[a*side+b]++,0);
  }
  assert.equal(actual.toString(16),mask);
  assert.ok(grid.every(value => value===1));
  anchors.set(mask,side);
}
for (const row of rows.cases) {
  const {input, mask, N, fixed, primary, independent} = row;
  const bit = k => 1n << BigInt(k-1);
  let inventory = input.labels.reduce((sum,k) => sum | bit(k),0n);
  assert.equal(inventory.toString(16),mask);
  for (const anchor of fixed) {
    assert.ok(anchors.has(anchor));
    const m = BigInt('0x'+anchor);
    assert.equal(inventory & m,0n);
    inventory |= m;
  }
  assert.equal(inventory,(1n << BigInt(N))-1n);
  assert.ok(findBoundaryMargin(input.labels,input.width).margin >= input.margin);
  assert.deepEqual(solveProjection(input,primary.rounds.map(r => r.limit)),primary);
  assert.equal(primary.status,'excluded');
  assert.deepEqual(replayProjectionCertificate(input,primary.rounds.map(r => r.pending)),independent);
  console.log(N,input.width,mask,independent.ordinal,'excluded');
}
