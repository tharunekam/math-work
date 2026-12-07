'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const root = path.resolve(__dirname, '..');
const read = name => fs.readFileSync(path.join(root, name), 'utf8');
const range = n => Array.from({length:n}, (_,i) => i);

function bhrBlocks() {
  // Example 3.1 in Banakh--Hetman--Ravsky, as developed in the four-design census.
  const bases = [[0,2,13,37,51,52],[0,5,10,15,60,65],[0,6,12,32,39,40],
    [0,21,22,38,43,55],[0,25,34,41,54,57],[2,3,21,33,49,60],
    [6,9,22,41,52,60],[20,22,24,26,28,65],[20,25,30,35,60,61],
    [40,42,44,46,48,65],[40,45,50,55,60,62]];
  function translate(x, g) {
    if (x === 65) return 65;
    if (x >= 60) return 60 + (x - 60 + g) % 5;
    const y = x % 20;
    return 20*Math.floor(x/20) + 10*((Math.floor(y/10)+Math.floor(g/10))%2)
           + (y%10 + g%10)%10;
  }
  const table = new Map();
  for (const base of bases) for (const g of range(20)) {
    const block = base.map(x => translate(x,g)).sort((a,b) => a-b);
    table.set(block.join(','),block);
  }
  return [...table.values()];
}
function popcount(x) {
  let n = 0;
  while (x) { x &= x-1n; n++; }
  return n;
}
function enumerate(blocks) {
  assert.equal(blocks.length,143);
  const pairs = new Set(), rows = [], pivots = Array(66).fill(0n);
  for (const block of blocks) {
    assert.equal(new Set(block).size,6);
    assert.ok(block.every(x => Number.isInteger(x) && 0 <= x && x < 66));
    for (let i=0;i<6;i++) for (let j=0;j<i;j++) {
      const key = 66*Math.max(block[i],block[j])+Math.min(block[i],block[j]);
      assert.ok(!pairs.has(key)); pairs.add(key);
    }
    let row = block.reduce((w,x) => w | 1n<<BigInt(x),0n);
    rows.push(row);
    for (let c=0;c<66 && row;c++) if (row & 1n<<BigInt(c)) {
      if (pivots[c]) row ^= pivots[c];
      else { pivots[c] = row; break; }
    }
  }
  assert.equal(pairs.size,2145);
  const basis = [];
  for (let f=0; f<66; f++) if (!pivots[f]) {
    let w = 1n<<BigInt(f);
    for (let c=65;c>=0;c--) if (popcount(w&pivots[c])%2) w |= 1n<<BigInt(c);
    assert.ok(rows.every(b => popcount(w&b)%2 === 0));
    basis.push(w);
  }
  const words = [0n];
  for (const b of basis) for (let j=words.length-1;j>=0;j--) words.push(words[j]^b);
  assert.equal(new Set(words).size,2**basis.length);
  const weights = {};
  for (const w of words) { const h = popcount(w); weights[h] = 1+(weights[h] || 0); }
  return {rank:66-basis.length, weights};
}
const rows = read('catalogue-extremal-projections/small-trade-distance/catalogues.txt')
  .trim().split(/\r?\n/).map(s => s.trim().split(/\s+/).map(x => Number(x)-1));
const tables = [rows.slice(0,143),rows.slice(143,286),rows.slice(286),bhrBlocks(),
  JSON.parse(read('new-direction-designs/direction-design-1.json')).blocks,
  JSON.parse(read('new-direction-designs/klein-four-design.json')).blocks];
const result = tables.map(enumerate);
assert.deepEqual(result.map(x=>x.rank),[64,64,64,53,51,52]);
assert.ok(result.every(x=>!x.weights[14]));
console.log(JSON.stringify(result,null,2));
