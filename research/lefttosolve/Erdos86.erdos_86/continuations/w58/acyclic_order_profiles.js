// Run with node acyclic_order_profiles.js. No dependencies.
"use strict";

const bit = i => 1 << i;
const least = set => 31 - Math.clz32(set & -set);

function cube(n) {
  const size = bit(n), shore = size / 2, subsets = bit(shore);
  const pop = new Uint8Array(subsets);
  for (let s = 1; s < subsets; s++) pop[s] = 1 + pop[s & (s - 1)];
  const sides = [[], []], index = [], faces = [];
  for (let v = 0; v < size; v++) {
    const side = sides[pop[v] % 2];
    index[v] = side.length;
    side.push(v);
  }
  const neighbors = sides.map(side => side.map(v => {
    let set = 0;
    for (let i = 0; i < n; i++) set |= bit(index[v ^ bit(i)]);
    return set;
  }));
  for (let x = 0; x < size; x++) {
    for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) {
      const a = bit(i), b = bit(j);
      if (x & (a | b)) continue;
      const pair = [0, 0];
      for (const v of [x, x ^ a, x ^ b, x ^ a ^ b])
        pair[pop[v] % 2] |= bit(index[v]);
      faces.push(pair);
    }
  }
  return {n, size, shore, subsets, pop, sides, index, neighbors, faces};
}

// Tables for the low and high bytes of a parity-shore subset.
function bitTable(p) {
  const t = new Uint16Array(512);
  for (let x = 1; x < 256; x++) {
    const i = least(x), r = x & (x - 1);
    t[x] = t[r] | (i < p.length ? bit(p[i]) : 0);
    t[x + 256] = t[r + 256] | (i + 8 < p.length ? bit(p[i + 8]) : 0);
  }
  return t;
}
const apply = (t, mask) => t[mask & 255] | t[256 + (mask >> 8)];

function isometries(c) {
  const group = [];
  function visit(p) {
    if (p.length < c.n) {
      for (let j = 0; j < c.n; j++) if (!p.includes(j)) visit([...p, j]);
      return;
    }
    const px = new Uint8Array(c.size);
    for (let x = 1; x < c.size; x++)
      px[x] = px[x & (x - 1)] | bit(p[least(x)]);
    for (const t of c.sides[0]) {
      const [even, odd] = c.sides.map(side => side.map(v => c.index[px[v] ^ t]));
      const inverse = [];
      odd.forEach((v, i) => { inverse[v] = i; });
      group.push([bitTable(even), bitTable(odd), bitTable(inverse)]);
    }
  }
  visit([]);
  return group;
}

function safePrefixTables(c) {
  const g = isometries(c), count = c.subsets;
  const rowOf = new Int16Array(count).fill(-1);
  const transporter = new Uint16Array(count), rows = [];
  for (let e = 0; e < count; e++) {
    if (rowOf[e] >= 0) continue;
    const stabilizer = [];
    g.forEach((t, i) => {
      const v = apply(t[0], e);
      if (v === e) stabilizer.push(i);
      rowOf[v] = rows.length;
      transporter[v] = i;
    });
    const canonical = new Uint16Array(count), seen = new Uint8Array(count);
    const safe = [];
    for (let o = 0; o < count; o++) {
      if (seen[o]) continue;
      for (const i of stabilizer) {
        const v = apply(g[i][1], o);
        seen[v] = 1;
        canonical[v] = o;
      }
      if (!c.faces.some(([a, b]) => (a & e) === a && (b & o) === 0))
        safe.push(o);
    }
    rows.push({e, canonical, safe, score: new Int8Array(count)});
  }
  function get(e, o) {
    const r = rows[rowOf[e]];
    return r.score[r.canonical[apply(g[transporter[e]][2], o)]];
  }
  return {rows, get};
}

// Each step contributes 1 + high - low so that -1 can encode impossible states.
function bestTail(c, table, k, scope) {
  const pts = [0, 1].map(shore =>
    Array.from({length: c.n + 1}, (_, d) =>
      1 + Number(d >= k && (scope === "both" || shore === 1)) -
      Number(d <= c.n + 1 - k &&
        (scope === "both" || (scope === "odd" ? shore === 1 : shore === 0)))));
  for (const r of table.rows) {
    r.score.fill(-1);
    for (const o of r.safe) {
      if (!r.e && !o) { r.score[0] = 0; continue; }
      let best = -1;
      for (let m = r.e; m; m &= m - 1) {
        const i = least(m), old = table.get(r.e ^ bit(i), o);
        const d = c.n - c.pop[o & c.neighbors[0][i]];
        if (old >= 0) best = Math.max(best, old + pts[0][d]);
      }
      for (let m = o; m; m &= m - 1) {
        const i = least(m), old = table.get(r.e, o ^ bit(i));
        const d = c.pop[r.e & c.neighbors[1][i]];
        if (old >= 0) best = Math.max(best, old + pts[1][d]);
      }
      if (best < 0) throw Error("unreachable safe prefix");
      r.score[o] = best;
    }
  }
  return table.get(c.subsets - 1, c.subsets - 1) - c.size;
}

function cliqueMaximum(c) {
  const omega = c.sides[1].map(v => {
    const need = new Uint16Array(bit(c.n)), best = new Uint8Array(c.subsets);
    for (let axes = 1; axes < bit(c.n); axes++) {
      const i = least(axes), rest = axes & (axes - 1);
      let req = need[rest];
      for (let m = rest; m; m &= m - 1)
        req |= bit(c.index[v ^ bit(i) ^ bit(least(m))]);
      need[axes] = req;
      best[req] = Math.max(best[req], c.pop[axes]);
    }
    // Subset maxima turn pair-neighbor requirements into clique numbers.
    for (let i = 0; i < c.shore; i++)
      for (let s = 0; s < c.subsets; s++)
        if (s & bit(i)) best[s] = Math.max(best[s], best[s ^ bit(i)]);
    return best;
  });
  const score = new Uint8Array(c.subsets);
  for (let s = 1; s < c.subsets; s++) {
    for (let m = s; m; m &= m - 1) {
      const i = least(m), prev = s ^ bit(i);
      score[s] = Math.max(score[s], score[prev] + omega[i][prev]);
    }
  }
  return score[c.subsets - 1];
}

// Decode independently using the lower endpoint with its direction bit removed.
function inspectOrder(n, order) {
  const size = bit(n), shore = size / 2, rank = new Array(size).fill(-1);
  if (order.length !== size) throw Error("order length");
  order.forEach((v, i) => {
    if (!Number.isInteger(v) || v < 0 || v >= size || rank[v] !== -1)
      throw Error("invalid vertex");
    rank[v] = i;
  });
  function isOdd(v) {
    let odd = false;
    while (v) { odd = !odd; v &= v - 1; }
    return odd;
  }
  const id = (v, i) => i * shore + (v & (bit(i) - 1)) + ((v >> (i + 1)) << i);
  const degrees = new Uint8Array(size), rows = Array(n).fill(0), faces = [];
  let mask = 0n;
  for (let x = 0; x < size; x++) for (let i = 0; i < n; i++) {
    if (x & bit(i)) continue;
    const y = x ^ bit(i);
    if ((rank[x] < rank[y]) !== isOdd(x)) {
      mask |= 1n << BigInt(id(x, i));
      rows[i]++; degrees[x]++; degrees[y]++;
    }
    for (let j = 0; j < i; j++) if (!(x & bit(j)))
      faces.push([id(x, i), id(x, j), id(x ^ bit(j), i), id(y, j)]);
  }
  const retained = e => !!(mask & (1n << BigInt(e)));
  if (faces.some(f => f.every(retained))) throw Error("full square");
  const emptyTrap = faces.find(f => f.every(e => !retained(e)) &&
    f.every(e => faces.some(g => g.includes(e) && g.every(j => j === e || retained(j)))));
  return {mask: mask.toString(16), rows, degrees: Array.from(degrees), emptyTrap};
}

function localComparisons(n) {
  const c = cube(n), pairs = [];
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++) pairs.push([j, i]);
  const total = 4 ** pairs.length;
  let acyclic = 0, maximum = 0, minimum = Infinity;
  for (let labels = 0; labels < total; labels++) {
    const out = c.sides[1].map(() => []), degree = new Uint8Array(c.shore);
    const wins = c.sides[1].map(() => new Uint32Array(n));
    let code = labels;
    for (const [i, j] of pairs) {
      const a = (code & 2) ? j : i, highBit = code & 1;
      code >>= 2;
      for (let v = 0; v < c.shore; v++) {
        const x = c.sides[1][v], w = c.index[x ^ bit(i) ^ bit(j)];
        if ((x >> a & 1) !== highBit) continue;
        out[w].push(v); degree[v]++;
        wins[v][i] |= bit(j); wins[v][j] |= bit(i);
      }
    }
    const queue = [];
    for (let v = 0; v < c.shore; v++) if (degree[v] === 0) queue.push(v);
    for (let k = 0; k < queue.length; k++)
      for (const w of out[queue[k]]) if (--degree[w] === 0) queue.push(w);
    if (queue.length !== c.shore) continue;
    acyclic++;
    let sum = 0;
    for (let v = 0; v < c.shore; v++) {
      let best = 0;
      for (let axes = 1; axes < bit(n); axes++) {
        let clique = true;
        for (let m = axes; m; m &= m - 1) {
          const i = least(m);
          if ((axes ^ bit(i)) & ~wins[v][i]) { clique = false; break; }
        }
        if (clique) best = Math.max(best, c.pop[axes]);
      }
      sum += best;
    }
    if (sum !== (n + 1) * c.size / 4) throw Error("local comparison cap");
    minimum = Math.min(minimum, sum);
    maximum = Math.max(maximum, sum);
  }
  return {n, labelings: total, acyclic, minimum, maximum};
}

// Check the fourfold multiplicity of every transverse comparison failure.
function fourShoreOrders() {
  const c = cube(4), vertices = c.sides[1].slice(), rank = new Uint8Array(c.size);
  let orders = 0, clean = 0, smallestPositive = Infinity;
  function visit(depth) {
    if (depth < vertices.length) {
      for (let j = depth; j < vertices.length; j++) {
        [vertices[j], vertices[depth]] = [vertices[depth], vertices[j]];
        visit(depth + 1);
        [vertices[j], vertices[depth]] = [vertices[depth], vertices[j]];
      }
      return;
    }
    orders++;
    vertices.forEach((v, i) => { rank[v] = i; });
    let defects = 0, contextDependent = false;
    for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) {
      const A = bit(i) | bit(j), B = 15 ^ A, prediction = new Map();
      let count = 0;
      const errors = [0, 0, 0, 0];
      for (const v of vertices) {
        const sign = rank[v] > rank[v ^ A];
        if (sign !== (rank[v ^ B] > rank[v ^ A ^ B])) count++;
        for (let label = 0; label < 4; label++) {
          const axis = label & 2 ? j : i;
          if (sign !== ((v >> axis & 1) === (label & 1))) errors[label]++;
        }
        const key = v & A;
        if (prediction.has(key) && prediction.get(key) !== sign) contextDependent = true;
        prediction.set(key, sign);
      }
      if (count % 4) throw Error("transverse flip multiplicity");
      if (2 * Math.min(...errors) !== count) throw Error("two-context repair cost");
      defects += count;
    }
    if (contextDependent !== (defects > 0)) throw Error("parity-slice criterion");
    if (!defects) clean++;
    else smallestPositive = Math.min(smallestPositive, defects);
  }
  visit(0);
  return {orders, clean, smallestPositive};
}

const WITNESSES = [["balanced",4,[5,4,6,0,7,15,2,3,11,10,14,12,13,8,9,1]],["uncompletable",4,[0,4,15,2,11,10,13,3,8,14,9,7,1,12,5,6]],["odd",4,[15,13,12,9,11,8,10,5,7,4,3,2,6,14,0,1]],["cross",5,[30,28,29,26,24,25,22,20,18,16,17,21,23,14,12,10,8,9,13,6,7,15,31,27,19,11,5,4,3,2,1,0]]];

const answer = {maxima: [], witnesses: [], twoBitOrders: [3, 4].map(localComparisons), transverseQ4: fourShoreOrders()};
for (let n = 3; n <= 5; n++) {
  const c = cube(n), prefix = safePrefixTables(c), tails = [];
  for (let k = Math.floor((n + 1) / 2) + 1; k <= n; k++)
    tails.push({k, both: bestTail(c, prefix, k, "both"), odd: bestTail(c, prefix, k, "odd"),
      cross: bestTail(c, prefix, k, "cross")});
  answer.maxima.push({n, clique: cliqueMaximum(c), tails});
}
for (const [name, n, order] of WITNESSES) {
  const v = inspectOrder(n, order);
  answer.witnesses.push({name, n, order, ...v});
}
console.log(JSON.stringify(answer, null, 2));
