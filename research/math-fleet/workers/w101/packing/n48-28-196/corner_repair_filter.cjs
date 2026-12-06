"use strict";

// A free cell with blocked neighbors on perpendicular sides must be a corner
// of its covering tile. Each option records every fixed tile that must move
// for its proposed position, including the proposed label itself if placed.
function makeCornerFilter(row) {
  const {side, tiles, pieces} = row;
  if (pieces.length > 64) throw Error("This inventory exceeds two 32-bit masks");
  const owner = new Int16Array(side * side);
  owner.fill(-1);
  const index = new Map(pieces.map((p, i) => [p.k, i]));
  for (const [i, p] of pieces.entries()) {
    for (let y = p.y; y < p.y + p.height; y++) for (let x = p.x; x < p.x + p.width; x++) {
      if (owner[y * side + x] !== -1) throw Error("Overlapping base geometry");
      owner[y * side + x] = i;
    }
  }
  function mask(i) {
    return i < 0 ? [0, 0] : i < 32 ? [1 << i, 0] : [0, 1 << (i - 32)];
  }
  function at(x, y) {
    return x < 0 || y < 0 || x >= side || y >= side ? -2 : owner[y * side + x];
  }
  const rules = [];
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
    const center = at(x, y);
    for (const dx of [-1, 1]) for (const dy of [-1, 1]) {
      const alongX = at(x + dx, y), alongY = at(x, y + dy);
      if (alongX === -1 || alongY === -1 || alongX === center || alongY === center) continue;
      const [needL, needH] = mask(center), [xL, xH] = mask(alongX), [yL, yH] = mask(alongY);
      const blockL = xL | yL, blockH = xH | yH, options = [];
      for (const k of tiles) for (let rot = 0; rot < 2; rot++) {
        const w = k + rot, h = k + 1 - rot;
        const left = dx === -1 ? x : x - w + 1, top = dy === -1 ? y : y - h + 1;
        if (left < 0 || top < 0 || left + w > side || top + h > side) continue;
        let [lo, hi] = mask(index.get(k) ?? -1);
        for (let i = 0; i < pieces.length; i++) {
          const p = pieces[i];
          if (p.x >= left + w || p.x + p.width <= left || p.y >= top + h || p.y + p.height <= top) continue;
          if (i < 32) lo |= 1 << i; else hi |= 1 << (i - 32);
        }
        if ((blockL & lo) || (blockH & hi)) continue;
        if (options.some(([a, b]) => !(a & ~lo) && !(b & ~hi))) continue;
        for (let i = options.length - 1; i >= 0; i--) {
          if (!(lo & ~options[i][0]) && !(hi & ~options[i][1])) options.splice(i, 1);
        }
        options.push([lo, hi]);
      }
      rules.push({needL, needH, blockL, blockH, options});
    }
  }
  function permits(removed) {
    let lo = 0, hi = 0;
    for (const k of removed) {
      const i = index.get(k);
      if (i == null) throw Error("A removal is not in the original packing");
      if (i < 32) lo |= 1 << i; else hi |= 1 << (i - 32);
    }
    for (const q of rules) {
      if (q.needL & ~lo || q.needH & ~hi || q.blockL & lo || q.blockH & hi) continue;
      if (!q.options.some(([a, b]) => !(a & ~lo) && !(b & ~hi))) return false;
    }
    return true;
  }
  return {permits, rules: rules.length};
}

// Independent reference: reconstruct the fixed cell grid, sum occupied cells
// in each rectangle with a 2-D prefix table, and test every active corner.
function reference(row, removed) {
  const {side, pieces, tiles} = row, stride = side + 1;
  const occupied = new Uint8Array(side * side), labels = new Set(tiles);
  for (const p of pieces) if (!removed.has(p.k)) {
    labels.delete(p.k);
    for (let y = p.y; y < p.y + p.height; y++)
      for (let x = p.x; x < p.x + p.width; x++) occupied[y * side + x] = 1;
  }
  const prefix = new Int32Array(stride * stride);
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
    const j = (y + 1) * stride + x + 1;
    prefix[j] = occupied[y * side + x] + prefix[j - stride] + prefix[j - 1] - prefix[j - stride - 1];
  }
  const blocked = (x, y) => x < 0 || x >= side || y < 0 || y >= side || occupied[y * side + x];
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) if (!blocked(x, y)) {
    for (const dx of [-1, 1]) for (const dy of [-1, 1]) if (blocked(x + dx, y) && blocked(x, y + dy)) {
      let allowed = false;
      for (const k of labels) for (let rot = 0; rot < 2; rot++) {
        const w = k + rot, h = k + 1 - rot;
        const a = dx === -1 ? x : x - w + 1, b = dy === -1 ? y : y - h + 1;
        if (a < 0 || b < 0 || a + w > side || b + h > side) continue;
        const p = b * stride + a;
        if (prefix[p + h * stride + w] - prefix[p + h * stride] - prefix[p + w] + prefix[p] === 0)
          allowed = true;
      }
      if (!allowed) return false;
    }
  }
  return true;
}

function controls(rows, cases) {
  let random = 0x792dfe, checked = 0, accepted = 0, rejected = 0;
  const next = () => { random ^= random << 13; random ^= random >>> 17; random ^= random << 5; return random >>> 0; };
  for (const row of rows) {
    const f = makeCornerFilter(row);
    for (let i = 0; i < 48; i++) {
      const pct = Math.floor(i * 101 / 48);
      const removed = new Set(row.pieces.filter(() => next() % 100 < pct).map(p => p.k));
      const a = f.permits(removed), b = reference(row, removed);
      if (a !== b) throw Error("Corner control disagreement on " + row.first_mask + "/" + i);
      checked++; if (a) accepted++; else rejected++;
    }
  }
  let positive = 0;
  for (const record of cases) {
    const b = record.first_square;
    const pieces = b.coordinates.map(([k,x,y,width,height]) => ({k,x,y,width,height}));
    const row = {side:b.side, pieces, tiles:pieces.map(p => p.k)}, f = makeCornerFilter(row);
    for (let i = 0; i < 16; i++) {
      const moved = new Set(pieces.filter(() => (next() & 1) !== 0).map(p => p.k));
      if (!reference(row, moved) || !f.permits(moved)) throw Error("Rejected known square");
      positive++;
    }
  }
  return {independent_comparisons:checked, accepted, rejected, known_square_subsets:positive};
}
module.exports = {makeCornerFilter, reference, controls};
