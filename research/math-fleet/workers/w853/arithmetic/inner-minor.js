"use strict";

const { distanceMinor, gapTranslate } = require('./distance-minor');

// The diagonal stays zero. For distance d in 1..weights.length use weights[d-1];
// all greater distances retain weight d. The same original coordinates are used
// after deletion. The complete arithmetic, including endpoint counts, is exact.
function innerMinor(n, weights, deletedRows = [], deletedColumns = []) {
  if (!Number.isSafeInteger(n) || n < 0) throw Error('invalid matrix size');
  if (!Array.isArray(weights) || weights.length > Math.max(0, n - 1))
    throw Error('invalid initial distance interval');
  const values = weights.map(w => {
    if ((typeof w !== 'bigint' && !Number.isSafeInteger(w)) || w < 0)
      throw Error('band weights must be nonnegative integers');
    return BigInt(w);
  });
  const radius = values.length;
  if (radius === 0) return distanceMinor(n, deletedRows, deletedColumns);
  function retained(deleted) {
    const flags = Array(n).fill(true);
    for (const i of deleted) {
      if (!Number.isInteger(i) || i < 0 || i >= n || !flags[i])
        throw Error('invalid or repeated deleted index');
      flags[i] = false;
    }
    return flags;
  }
  const rows = retained(deletedRows), cols = retained(deletedColumns);
  if (deletedRows.length !== deletedColumns.length) throw Error('nonsquare minor');
  function suffix(flags) {
    const v = Array(n + 1).fill(0);
    for (let i = n - 1; i >= 0; --i) v[i] = v[i + 1] + Number(flags[i]);
    return v;
  }
  const futureRows = suffix(rows), futureCols = suffix(cols);
  const width = 1n << BigInt(radius), maskLimit = width - 1n, oldest = width >> 1n;
  const ageWeight = BigInt(radius);
  const base = BigInt(n + 1);
  const pack = (u, l, r, c) => ((BigInt(u) * base + BigInt(l)) * width + r) * width + c;
  const population = new Map([[0n, 0]]);
  function pop(mask) {
    if (!population.has(mask)) {
      let count = 0;
      for (let x = mask; x; x &= x-1n) ++count;
      population.set(mask,count);
    }
    return population.get(mask);
  }

  // Indexed by the mask of pending OPPOSITE endpoints. A move opens, closes
  // a mature endpoint, or closes a particular recent endpoint with its weight.
  const moveCache = new Map();
  function moves(mask, present) {
    const cacheKey = 2n*mask + BigInt(present);
    if (moveCache.has(cacheKey)) return moveCache.get(cacheKey);
    const result = [];
    function add(keep, opens, closeMature, factor) {
      result.push({older: Number((keep & oldest) !== 0n),
        shifted: (keep << 1n) & maskLimit, opens, closeMature, factor});
    }
    if (present) {
      add(mask, 1n, 0, 1n);
      add(mask, 0n, 1, 1n);
      for (let d = 0, bit = 1n; d < radius; ++d, bit <<= 1n)
        if ((mask & bit) && values[d] !== 0n) add(mask ^ bit, 0n, 0, values[d]);
    } else {
      add(mask, 0n, 0, 1n);
    }
    moveCache.set(cacheKey, result);
    return result;
  }

  // u,l are mature pending row/column counts. v[i,j] represents histories
  // with precisely i,j unmarked mature pending endpoints; all others are marked.
  let current = new Map([[0n, {u:0, l:0, r:0n, c:0n, v:[1n]}]]);
  for (let at = 0; at < n; ++at) {
    const out = new Map();
    function block(u,l,r,c) {
      if (u + pop(r) > futureCols[at + 1] || l + pop(c) > futureRows[at + 1]) return null;
      const key = pack(u,l,r,c);
      if (!out.has(key)) out.set(key, {u,l,r,c,v:Array((u+1)*(l+1)).fill(0n)});
      return out.get(key);
    }
    for (const {u,l,r,c,v} of current.values()) {
      for (const row of moves(c,rows[at])) for (const col of moves(r,cols[at])) {
        if (row.closeMature > l || col.closeMature > u) continue;
        const uNew = u - col.closeMature + col.older, lNew = l - row.closeMature + row.older;
        const dest = block(uNew,lNew,col.shifted | row.opens,row.shifted | col.opens);
        if (!dest) continue;
        const widthNew = lNew+1, youngFactors = row.factor*col.factor;
        for (let i=0; i <= u-col.closeMature; ++i) for (let j=0; j <= l-row.closeMature; ++j) {
          const old = v[i*(l+1)+j];
          if (!old) continue;
          let amount = old*youngFactors;
          if (row.closeMature) amount *= BigInt(l-j);
          if (col.closeMature) amount *= BigInt(u-i);
          // An age-radius endpoint matures. Its R earlier gaps give R possible
          // prior marks; one additional option leaves it unmarked.
          const pos = i*widthNew+j;
          if (col.older && row.older) {
            dest.v[pos] += amount*ageWeight*ageWeight;
            dest.v[pos+1] += amount*ageWeight;
            dest.v[pos+widthNew] += amount*ageWeight;
            dest.v[pos+widthNew+1] += amount;
          } else if (col.older || row.older) {
            dest.v[pos] += amount*ageWeight;
            dest.v[pos+(col.older ? widthNew : 1)] += amount;
          } else {
            dest.v[pos] += amount;
          }
        }
      }
    }
    if (at+1<n) for (const {u,l,v} of out.values()) gapTranslate(v,u,l);
    current = out;
  }
  return current.get(0n)?.v[0] || 0n;
}

module.exports = { innerMinor };
