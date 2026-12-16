function popcount(x) {
  let n = x;
  n -= (n >>> 1) & 0x55555555;
  n = (n & 0x33333333) + ((n >>> 2) & 0x33333333);
  return (((n + (n >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

export function fullLines(rows) {
  const blocks = [...rows];
  for (let i = 0; i < 13; ++i) {
    for (let j = 0; j < i; ++j) {
      const pair = (1 << i) | (1 << j);
      if (!rows.some(m => (m & pair) === pair)) blocks.push(pair);
    }
  }
  return blocks;
}

export function coloring(masks, k, fixSpokes = false) {
  const n = masks.length;
  const all = (1 << k) - 1;
  const neighbors = masks.map((m, i) =>
    masks.map((s, j) => (i !== j && (m & s) !== 0) ? j : -1).filter(j => j >= 0));
  const atVertex = Array.from({length: 13}, (_, v) =>
    masks.map((m, i) => (m & (1 << v)) !== 0 ? i : -1).filter(i => i >= 0));

  const assignment = new Int8Array(n);
  assignment.fill(-1);
  const avail = new Uint16Array(n).fill(all);
  const blocks = Array.from({length: n}, () => new Uint8Array(k));
  const used = new Uint8Array(k);
  let remaining = n;
  let visits = 0;
  let restarts = 0;

  function put(i, c) {
    assignment[i] = c;
    used[c]++;
    --remaining;
    for (const j of neighbors[i]) {
      if (blocks[j][c]++ === 0) avail[j] &= ~(1 << c);
    }
  }

  function remove(i, c) {
    for (const j of neighbors[i]) {
      if (--blocks[j][c] === 0) avail[j] |= 1 << c;
    }
    assignment[i] = -1;
    used[c]--;
    ++remaining;
  }

  if (fixSpokes) {
    for (let j = 0; j < 12; ++j) {
      const i = masks.indexOf((1 << 12) | (1 << j));
      if (i < 0 || (avail[i] & (1 << j)) === 0) throw Error("missing or conflicting spoke");
      put(i, j);
    }
  }

  function viableAtVertices() {
    for (const incident of atVertex) {
      const pending = incident.filter(i => assignment[i] < 0).sort((a,b) => popcount(avail[a]) - popcount(avail[b]));
      if (pending.length < 2 || pending.every(i => popcount(avail[i]) >= pending.length)) continue;
      const match = new Int16Array(k).fill(-1);
      const marked = new Uint16Array(k);
      function augment(i, round) {
        for (let bits = avail[i]; bits; bits &= bits - 1) {
          const c = 31 - Math.clz32(bits & -bits);
          if (marked[c] === round) continue;
          marked[c] = round;
          if (match[c] < 0 || augment(match[c], round)) { match[c] = i; return true; }
        }
        return false;
      }
      for (let j = 0; j < pending.length; ++j) if (!augment(pending[j], j + 1)) return false;
    }
    return true;
  }

  function hash(v, seed) {
    let x = (v ^ seed) >>> 0;
    x = Math.imul(x ^ (x >>> 16), 0x7feb352d);
    x = Math.imul(x ^ (x >>> 15), 0x846ca68b);
    return (x ^ (x >>> 16)) >>> 0;
  }

  function search(seed, budget) {
    if (remaining === 0) return 1;
    if (++visits > budget) return -1;
    let next = -1, min = k + 1, bestDegree = -1, tie = -1;
    for (let i = 0; i < n; ++i) {
      if (assignment[i] >= 0) continue;
      const size = popcount(avail[i]);
      if (!size) return 0;
      if (size > min) continue;
      let degree = 0;
      for (const j of neighbors[i]) if (assignment[j] < 0) degree++;
      const h = hash(i + 1, seed);
      if (size < min || degree > bestDegree || (degree === bestDegree && h > tie)) {
        next = i; min = size; bestDegree = degree; tie = h;
      }
    }
    if (fixSpokes && min < 5 && !viableAtVertices()) return 0;

    const choices = [];
    let unused = false;
    for (let bits = avail[next]; bits; bits &= bits - 1) {
      const c = 31 - Math.clz32(bits & -bits);
      if (used[c] === 0) {
        if (unused) continue;
        unused = true;
      }
      let cost = 0;
      for (const j of neighbors[next]) if (assignment[j] < 0 && (avail[j] & (1 << c))) {
        cost += 4096 >> Math.min(10, popcount(avail[j]));
      }
      choices.push([cost, hash(next * 19 + c, seed), c]);
    }
    choices.sort((a,b) => a[0] - b[0] || a[1] - b[1]);
    for (const [, , c] of choices) {
      put(next,c);
      const result = search(seed,budget);
      if (result === 1) return 1;
      remove(next,c);
      if (result < 0) return -1;
    }
    return 0;
  }

  for (let attempt = 0; ; ++attempt) {
    visits = 0;
    const budget = !fixSpokes || attempt >= 16 ? Infinity : 20000 * (1 + (attempt >> 2));
    const result = search(hash(20261209, attempt + 1), budget);
    if (result < 0) { restarts++; continue; }
    if (!result) return {colors:null,visits,restarts};
    const colors = Array.from(assignment);
    for (let i = 0; i < n; i++) {
      if (colors[i] < 0 || colors[i] >= k) throw Error("out-of-range color");
      for (const j of neighbors[i]) if (colors[i] === colors[j]) throw Error("clashing colors");
    }
    return {colors,visits,restarts};
  }
}

export function pack(colors, width) {
  let code = 0n;
  for (let i = colors.length - 1; i >= 0; --i) code = (code << BigInt(width)) | BigInt(colors[i]);
  return code;
}