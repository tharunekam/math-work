"use strict";

function parity(mask) {
  let result = 0;
  while (mask) {
    mask &= mask - 1;
    result ^= 1;
  }
  return result;
}

function check(ok) {
  if (!ok) throw new Error("hypercube minor certificate failed");
}

function inspect(m) {
  const labels = 2 ** m;
  const mask = labels - 1;
  const horizontal = 2 * m;
  const n = horizontal + 1;
  const vertices = 2 ** n;
  const neighbors = new Uint32Array(n);
  // Orient a Hamilton cycle, then orient unspecified pairs by index.
  for (let i = 0; i < horizontal; i++) {
    for (let j = i + 1; j < horizontal; j++) {
      if (i === 0 && j === horizontal - 1) neighbors[j] |= 1 << i;
      else neighbors[i] |= 1 << j;
    }
    if (i > 0) neighbors[i] |= 1 << horizontal;
  }
  neighbors[horizontal] = 1;
  const label = new Uint16Array(vertices);
  for (let x = 0; x < vertices; x++) {
    label[x] = (x >> horizontal) ? ((x >> m) & mask) : x & mask;
  }
  const position = (x, i) => x * n + i;
  const target = new Int8Array(vertices * n);
  const totals = new Int32Array(n);
  const times = new Uint16Array(vertices * n);
  const adj = Array.from({length: labels}, () => new Uint8Array(labels));
  let edges = 0;
  let squares = 0;
  for (let x = 0; x < vertices; x++) {
    for (let i = 0; i < n; i++) {
      if ((x >> i) & 1) continue;
      const y = x ^ (1 << i);
      const sign = 1 - 2 * parity(x & neighbors[i]);
      const same = label[x] === label[y];
      const value = same ? sign : 0;
      target[position(x,i)] = target[position(y,i)] = value;
      totals[i] += value;
      adj[label[x]][label[y]] = adj[label[y]][label[x]] = 1;
      edges++;
    }
  }
  for (const v of totals) check(v === 0);
  let reached = 0;
  for (let a = 0; a < labels; a++) {
    const start = a + (a << m);
    const seen = new Set([start]);
    const queue = [start];
    for (let j = 0; j < queue.length; j++) {
      for (let i = 0; i < n; i++) {
        const y = queue[j] ^ (1 << i);
        if (label[y] === a && !seen.has(y)) {
          queue.push(y);
          seen.add(y);
        }
      }
    }
    check(seen.size === 2 * labels);
    reached += seen.size;
    for (let b = 0; b < labels; b++) check(adj[a][b]);
  }
  check(reached === vertices);
  let innerProducts = 0;
  for (let a = 0; a < labels; a++) for (let b = a; b < labels; b++) {
    let inner = 0;
    for (let t = 0; t < labels; t++) inner += 1 - 2 * parity(t & (a ^ b));
    check(inner === (a === b ? labels : 0));
    innerProducts++;
  }
  const present = new Uint8Array(vertices*n);
  for (let t = 0; t < labels; t++) {
    for (let x = 0; x < vertices; x++) for (let i = 0; i < n; i++) {
      const y = x ^ (1 << i);
      const exponent = parity(x & neighbors[i]) ^ parity(t & label[x]) ^ parity(t & label[y]);
      present[position(x,i)] = 1-exponent;
      times[position(x,i)] += 1-exponent;
    }
    for (let x = 0; x < vertices; x++) {
      for (let i = 0; i < n; i++) if (!(x & (1 << i))) {
        for (let j = i+1; j < n; j++) if (!(x & (1 << j))) {
          const side = [position(x,i), position(x,j), position(x^(1<<i),j), position(x^(1<<j),i)];
          let total = 0, fourSlots = 0;
          for (const e of side) {
            total += present[e];
            fourSlots += 2*(1+target[e]);
          }
          check(total === 1 || total === 3);
          check((fourSlots & 1) === 0);
          squares++;
        }
      }
    }
  }
  for (let e = 0; e < times.length; e++) check(2*times[e] === labels*(1+target[e]));
  return {m, dimension:n, labels, edges, checkedSignedSquares:squares,
    physicalFourSlotCongruences:squares/labels, directionalZeroSums:n, classPairs:innerProducts,
    certifiedMinimumOddCopies:labels};
}

const receipt = {schema:1, cases:[2,3,4,5,6].map(inspect)};
console.log(JSON.stringify(receipt,null,2));
