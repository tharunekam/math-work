"use strict";

function assert(condition, cause) {
  if (!condition) throw new Error(cause);
}

const base = i => 32n ** BigInt(2 * i + 4);
const label = j => 32n ** BigInt(2 * j + 1);
const bit = (mask, j) => (mask >> j) & 1;

function verify(x, y, delay) {
  const row = [];
  const released = new Set();
  const stage = new Map();
  for (let i = 0; i < 18; ++i) {
    const b = base(i);
    const sites = [];
    if (i % 2 === 0) {
      sites.push(b + BigInt(bit(x, (i / 2) % 4)));
    } else {
      sites.push(b);
      for (let j = 0; j < 4; ++j) {
        const discovered = ((j + delay) % 4) * 2 + 1;
        if (bit(y, j) && i >= j && i >= discovered && !released.has(j)) {
          sites.push(b + label(j));
          released.add(j);
          break;
        }
      }
    }
    for (const a of sites) {
      row.push(a);
      stage.set(a, i);
    }
  }
  for (let j = 0; j < 4; ++j) {
    assert(row.includes(base(2*j) + 1n) === !!bit(x, j), "wrong vertex marker");
  }
  const sums = new Set(), gaps = new Set();
  for (let i = 0; i < row.length; ++i) {
    for (let j = 0; j <= i; ++j) {
      if (i !== j) {
        const d = row[i] - row[j];
        assert(d > 0n && !gaps.has(d), "gap repeated or row unsorted");
        gaps.add(d);
        if (stage.get(row[i]) !== stage.get(row[j])) {
          assert(base(stage.get(row[i])) < 2n*d, "cross-stage bound failed");
        }
      }
      for (let k = 0; k <= j; ++k) {
        const s = String(row[i] + row[j] + row[k]);
        assert(!sums.has(s), "triple collision");
        sums.add(s);
      }
    }
  }
  for (let j = 0; j < 12; ++j) {
    assert(gaps.has(label(j)) === (j < 4 && !!bit(y, j)), "wrong gap marker");
  }
  const normalized = row.map(a => a-row[0]);
  const q = normalized[1];
  const decoded = [0n,q,...[...gaps].filter(d => d>q && gaps.has(d-q))];
  assert(decoded.length === normalized.length && decoded.every(a => normalized.includes(a)),
    "two-anchor decoding failed");
  return [sums.size,gaps.size];
}

let rows=0, sums=0, gaps=0;
for (let x=0; x<16; ++x) for (let y=0; y<16; ++y) for (let delay=0; delay<4; ++delay) {
  const [s,d]=verify(x,y,delay);
  rows++; sums+=s; gaps+=d;
}
console.log(JSON.stringify({rows,sums,gaps}));