import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const path = process.argv[2] ?? new URL('../../verification/total-10-billion/receipts.jsonl', import.meta.url);
const receipts = readFileSync(path, 'utf8').trim().split('\n').map(s => JSON.parse(s));
const H = 128000000000n;
const N = 210768n;
const first = 185564351n;
const last = 10000000000n;
const bands = new Map();
const totals = Array(6).fill(0n);
for (const row of receipts) {
  assert.equal(row.exit, 0);
  const [program, mode, n, lo, hi, height, jmin, jmax] = row.argv;
  assert(program);
  assert.equal(mode, '--total');
  assert.equal(n, '8782');
  assert.equal(BigInt(height), H);
  const m = /^total 8782 (\d+) (\d+) (\d+) (\d+) excludedHeight=(\d+) unsignedJ=(\d+) withRoots=(\d+) oddZ=(\d+) exact=(\d+) squares=(\d+) witnesses=(\d+)$/.exec(row.stdout.trim());
  assert(m);
  assert.deepEqual(m.slice(1, 6), [jmin, jmax, lo, hi, height]);
  assert.equal(BigInt(m[6]), BigInt(jmax) - BigInt(jmin) + 1n);
  assert.equal(m[11], '0');
  for (let i=0;i<6;i++) totals[i] += BigInt(m[6+i]);
  const key = lo + '/' + hi;
  if (!bands.has(key)) bands.set(key,{lo:BigInt(lo),hi:BigInt(hi),ranges:[]});
  bands.get(key).ranges.push([BigInt(jmin), BigInt(jmax)]);
}
const compare = (a,b)=>a<b?-1:a>b?1:0;
const output = [];
let next = first;
for (const {lo,hi,ranges} of [...bands.values()].sort((a,b)=>compare(a.lo,b.lo))) {
  assert.equal(lo,next);
  assert(lo<=hi && lo%2n===1n && hi%2n===0n && 3n*hi<2n*H);
  const cap = (hi**3n+N-1n)/(3n*H*(2n*H-3n*hi));
  let nextJ = 65n;
  for (const [a,b] of ranges.sort((x,y)=>compare(x[0],y[0]))) {
    assert.equal(a,nextJ);assert(a<=b);nextJ=b+1n;
  }
  assert.equal(nextJ,cap+1n);
  output.push({lo:String(lo),hi:String(hi),cap:String(cap),jobs:ranges.length});
  next=hi+1n;
}
assert.equal(next,last+1n);
assert.equal(receipts.length,259);
const cut = first-2n;
function capMargin(t){return 390n*((H-65n)**2n-(t+65n)**2n)-(t**3n-t+N);}
assert(capMargin(cut)>=0n && capMargin(first)<0n);
console.log(JSON.stringify({numberReceipts:receipts.length,bands:output,counters:totals.map(String),
  smallTotalMargin:String(capMargin(cut)),nextOddMargin:String(capMargin(first))},null,2));
