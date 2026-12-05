"use strict";

// All examples have at most 27 axes, so JS bit arithmetic uses exact integers.
function assert(condition, label) {
  if (!condition) throw Error(label);
}
function weight(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}
function basis(words) {
  const pivots = [];
  for (let x of words) {
    while (x) {
      const i = 31 - Math.clz32(x);
      if (!pivots[i]) { pivots[i] = x; break; }
      x ^= pivots[i];
    }
  }
  return pivots.filter(Boolean);
}
function span(generators) {
  const result = [0];
  for (const g of generators) {
    const old = result.length;
    for (let j = 0; j < old; ++j) result.push(result[j] ^ g);
  }
  return result;
}
function matrix(k, t) {
  const n = k ** t, rows = [];
  for (let i = 0; i < n; ++i) {
    let row = 0;
    for (let j = 0; j < n; ++j) {
      let a = i, b = j, allowed = true;
      for (let l = 0; l < t; ++l) {
        const delta = ((b % k) - (a % k) + k) % k;
        if (delta > 1) allowed = false;
        a = Math.floor(a / k); b = Math.floor(b / k);
      }
      if (allowed) row |= 1 << j;
    }
    rows.push(row);
  }
  return rows;
}
function check(k, t) {
  const rows = matrix(k, t), n = rows.length, size = 2 ** n;
  const cols = rows.map((_,j) =>
    rows.reduce((c,row,i) => c | (((row >>> j) & 1) << i), 0));
  const code = span(basis(cols)), rank = Math.log2(code.length);
  assert(rank === (k-1) ** t, "tensor rank");
  for (let j = 0; j < n; ++j) {
    assert((rows[j] & (1 << j)) && weight(rows[j]) === 2 ** t, "row shape");
  }
  const principal = Array(k).fill(0);
  function visit(free, last, depth) {
    const restricted = rows.filter((_,i) => free & (1 << i)).map(r => r & free);
    assert(basis(restricted).length === depth, "singular small principal minor");
    ++principal[depth];
    if (depth + 1 < k) for (let j = last + 1; j < n; ++j) {
      visit(free | (1 << j), j, depth + 1);
    }
  }
  visit(0, -1, 0);
  const small = n <= 16;
  const seen = small ? new Uint8Array(size) : null;
  let best = n + 1, phase = -1, cosets = 0, distanceSum = 0;
  let seed = 314159265, samples = small ? size : 2048;
  for (let l = 0; l < samples; ++l) {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    const b = small ? l : seed & (size-1);
    if (small && seen[b]) continue;
    let worst = 0, nearest = n;
    for (const c of code) {
      const v = b ^ c, w = weight(v);
      if (small) seen[v] = 1;
      if (w < nearest) nearest = w;
      worst = Math.max(worst, Math.abs(2*w-n));
    }
    ++cosets;
    if (small) distanceSum += nearest * code.length;
    if (worst < best) { best = worst; phase = b; }
  }
  assert(best*best <= 2*n*(rank+2)*Math.log(2), "degree band");
  const result = {k,t,n,rank,principal,phase,degreeBandNumerator:best,
                  phaseSearch:small ? "all cosets" : "2048 deterministic phases"};
  if (!small) return result;
  assert(cosets * code.length === size, "coset partition");
  result.cosets = cosets;
  result.transportBound = {summedNearestDistance:distanceSum, denominator:n*size};
  const out = new Uint32Array(size), retained = new Uint32Array(size);
  const counts = Array(n).fill(0);
  let actualBand = 0;
  for (let v = 0; v < size; ++v) {
    out[v] = v ? out[v & (v-1)] ^ cols[31-Math.clz32(v & -v)] : phase;
    retained[v] = out[v] ^ (weight(v)%2 ? size-1 : 0);
    actualBand = Math.max(actualBand, Math.abs(2*weight(retained[v])-n));
    for (let i = 0; i < n; ++i) {
      if (!(v & (1<<i)) && (retained[v] & (1<<i))) ++counts[i];
    }
  }
  assert(actualBand === best && counts.every(c => c === size/4), "graph density and band");
  const histogram = Array(5).fill(0);
  let opposite = 0;
  for (let v = 0; v < size; ++v) for (let i = 0; i < n; ++i) {
    const a = 1 << i;
    if (v & a) continue;
    assert(!((retained[v] ^ retained[v^a]) & a), "edge disagreement");
    for (let j = i+1; j < n; ++j) {
      const b = 1 << j;
      if (v & b) continue;
      const h = Number(Boolean(retained[v]&a)) + Number(Boolean(retained[v^b]&a));
      const z = Number(Boolean(retained[v]&b)) + Number(Boolean(retained[v^a]&b));
      ++histogram[h+z];
      if ((h===2 && z===0) || (h===0 && z===2)) ++opposite;
      const sinks = [v,v^a,v^b,v^a^b].filter(x => !(out[x] & (a|b))).length;
      assert(sinks===1, "square sink");
    }
  }
  assert(!histogram[0] && !histogram[4] && !opposite,"forbidden square");
  result.squaresByEdges=histogram; result.oppositeOnly=opposite;
  result.retainedPerDirection=counts[0];
  return result;
}
const examples = [[3,1],[4,1],[3,2],[4,2],[3,3]].map(([k,t]) => check(k,t));
console.log(JSON.stringify({examples}, null, 2));
