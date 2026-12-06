"use strict";

const {makeRoughIndex} = require("./rough_rank_index.cjs");

function pop32(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return Math.imul((x + (x >>> 4)) & 0x0f0f0f0f, 0x01010101) >>> 24;
}

// At row r, bit i denotes that 2*i+1 has no prime factor of rank at most r.
// Descending the rows adds the numbers whose smallest prime divisor just left.
// A signed prefix event is removed exactly at its exclusive right endpoint.
function transposedRows(target, blockSize = 65504) {
  if (blockSize <= 0 || blockSize % 32) throw Error("Block size must be a positive multiple of 32");
  const {x, z, a: last} = target, idx = makeRoughIndex(z);
  const count = Math.floor((z + 1) / 2), nwords = Math.ceil(count / 32);
  const head = new Int32Array(last+1).fill(-1), next = new Int32Array(count);
  const first = new Uint16Array(count), sieve = new Uint32Array(nwords);
  for (let r = last; r >= 2; r--) {
    const p = idx.primes[r-1];
    for (let i = (p-1)/2; i < count; i += p) first[i] = r;
  }
  for (let i = 0; i < count; i++) {
    const r = first[i];
    if (!r) sieve[i >>> 5] |= 1 << (i & 31);
    else { next[i] = head[r]; head[r] = i; }
  }
  const prefix = new Uint32Array(nwords+1);
  function population(stop) {
    const w = stop >>> 5, k = stop & 31;
    return prefix[w] + (k ? pop32(sieve[w] & (0xffffffff >>> (32-k))) : 0);
  }

  const events = new Int32Array(count+1), touched = new Uint8Array(count+1);
  const products = new Int32Array(z+2); products[0] = 1;
  let used = 1, total = 0;
  const rows = [];
  for (let a = last; a > 6; a--) {
    const p = idx.primes[a-1], r = a-1, q = idx.primes[r-1], threshold = (q+1)**2;
    for (let i = head[a]; i >= 0; i = next[i]) sieve[i >>> 5] |= 1 << (i & 31);
    const endpoints = [], oldSize = used;
    let active = 0, raw = 0;
    for (let i = 0; i < oldSize; i++) {
      const signed = products[i], d = Math.abs(signed)*p, c = signed > 0 ? -1 : 1;
      const n = Math.floor(x/d);
      if (n > z) {
        if (used === products.length || d > z) throw Error("Product outside bound");
        products[used++] = c*d;
      } else if (n >= threshold) {
        const stop = Math.floor((n+1)/2);
        if (!touched[stop]) { touched[stop] = 1; endpoints.push(stop); }
        events[stop] += c; active += c; raw++;
      }
    }
    if (!endpoints.length) continue;
    endpoints.sort((a,b) => a-b);
    for (let w = 0; w < nwords; w++) prefix[w+1] = prefix[w] + pop32(sieve[w]);
    const blocks = Array.from({length:Math.ceil(count/blockSize)}, () => ({
      positive: [], negative: [], weighted: 0
    }));
    let position = 0, value = 0, before = 0, nonzero = 0, direct = 0, maxWeight = 0;
    for (const stop of endpoints) {
      const delta = events[stop];
      if (delta) {
        nonzero++; direct += delta*population(stop);
        maxWeight = Math.max(maxWeight, Math.abs(active));
        while (position < stop) {
          const b = Math.floor(position/blockSize);
          const end = Math.min(stop, (b+1)*blockSize), after = population(end), hits = after-before;
          const entry = blocks[b], planes = active < 0 ? entry.negative : entry.positive;
          if (hits && active) {
            entry.weighted += hits*active;
            for (let bits = Math.abs(active); bits; bits = (bits & (bits-1)) >>> 0) {
              const j = 31-Math.clz32(bits & -bits);
              planes[j] = (planes[j] || 0) + hits;
            }
          }
          position = end; before = after;
        }
        active -= delta;
      }
      touched[stop] = 0; events[stop] = 0;
    }
    if (active) throw Error("Nonzero tail");
    let intersections = 0;
    for (const b of blocks) {
      let recomposed = 0;
      for (const [sign, planes] of [[1,b.positive],[-1,b.negative]]) {
        for (let j = 0; j < planes.length; j++) {
          if (planes[j]) { recomposed += sign*(2**j)*planes[j]; intersections++; }
        }
      }
      if (recomposed !== b.weighted) throw Error("Bit-plane dot product mismatch");
      value += recomposed;
    }
    if (value !== direct || !Number.isSafeInteger(value)) throw Error("Prefix transposition mismatch");
    total += value;
    rows.push({rank:r,prime:q,raw,nonzero,max_weight:maxWeight,intersections,value,blocks});
  }
  return {x,z,block_size:blockSize,total,rows};
}

module.exports = {transposedRows};
if (require.main === module) {
  const fs = require("node:fs");
  const [spec,which] = process.argv.slice(2);
  console.log(JSON.stringify(transposedRows(JSON.parse(fs.readFileSync(spec,"utf8"))[Number(which)])));
}
