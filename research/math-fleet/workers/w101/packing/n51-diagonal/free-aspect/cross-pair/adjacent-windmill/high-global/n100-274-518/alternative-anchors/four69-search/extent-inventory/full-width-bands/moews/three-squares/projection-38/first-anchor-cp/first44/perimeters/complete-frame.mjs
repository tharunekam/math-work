/** Search all integer placements of a prescribed full-area oblong inventory extending pinned poses. */
export function completeFrame(side, labels, pinned, limit = 10000, hint = [], propagate = null) {
  if (!Number.isSafeInteger(side) || side < 1 || !Number.isSafeInteger(limit) || limit < 0) {
    throw new Error("invalid side or node limit");
  }
  const keys = [...labels].sort((a, b) => a - b);
  const keySet = new Set(keys);
  const occupiedArea = keys.reduce((total, k) => total + k * (k + 1), 0);
  if (keys.some(k => !Number.isSafeInteger(k) || k <= 0) ||
      keySet.size !== keys.length || occupiedArea !== side * side) {
    throw new Error("expected distinct positive labels with exact area");
  }
  const poses = pinned.map(tile => tile.slice());
  const fixed = new Set(poses.map(tile => tile[0]));
  if (fixed.size !== pinned.length) throw new Error("duplicate pinned label");

  function overlaps(a, b) {
    return a[1] < b[1] + b[3] && b[1] < a[1] + a[3] &&
      a[2] < b[2] + b[4] && b[2] < a[2] + a[4];
  }
  function inBounds([, x, y, w, h]) {
    return x >= 0 && y >= 0 && x + w <= side && y + h <= side;
  }
  for (let i = 0; i < poses.length; i++) {
    const tile = poses[i];
    const [k, , , w, h] = tile;
    if (tile.length !== 5 || !tile.every(Number.isSafeInteger) || !keySet.has(k) ||
        Math.min(w, h) !== k || Math.max(w, h) !== k + 1 || !inBounds(tile) ||
        poses.slice(i + 1).some(other => overlaps(tile, other))) {
      throw new Error("invalid pinned tile");
    }
  }

  const tips = new Map(hint.map(tile => [tile[0], tile]));
  const sumCache = new Map();
  const bitLimit = (1n << BigInt(side + 1)) - 1n;
  let nodes = 0, cutoff = false, spanFails = 0, cornerFails = 0, answer = null;

  function possibleWidths(remaining, mask) {
    if (sumCache.has(mask)) return sumCache.get(mask);
    let sums = 1n;
    for (const k of remaining) {
      sums = (sums | (sums << BigInt(k)) | (sums << BigInt(k + 1))) & bitLimit;
    }
    if (sumCache.size < 150000) sumCache.set(mask, sums);
    return sums;
  }

  // Each slab has constant occupancy along every unit row (axis 0) or column (axis 1).
  function freeSlabs(axis, sums) {
    const stops = new Set([0, side]);
    for (const tile of poses) {
      stops.add(tile[2 - axis]);
      stops.add(tile[2 - axis] + tile[4 - axis]);
    }
    const cuts = [...stops].sort((a, b) => a - b);
    const slabs = [];
    for (let s = 0; s + 1 < cuts.length; s++) {
      const y = cuts[s], segments = [];
      for (const tile of poses) {
        if (tile[2 - axis] <= y && y < tile[2 - axis] + tile[4 - axis]) {
          segments.push([tile[1 + axis], tile[1 + axis] + tile[3 + axis]]);
        }
      }
      segments.sort((a, b) => a[0] - b[0]);
      segments.push([side, side]);
      const free = [];
      let x = 0;
      for (const [left, right] of segments) {
        if (left > x) {
          if (((sums >> BigInt(left - x)) & 1n) === 0n) return null;
          free.push([x, left]);
        }
        x = right;
      }
      slabs.push({y, top: cuts[s + 1], free});
    }
    return slabs;
  }

  function hintDistance(tile) {
    const old = tips.get(tile[0]);
    if (!old) return -tile[0] / 100;
    return Math.abs(tile[1] - old[1]) + Math.abs(tile[2] - old[2]) +
      (tile[3] === old[3] ? 0 : 0.6);
  }

  function search(remaining, mask) {
    if (++nodes > limit) {
      cutoff = true;
      return false;
    }
    if (!remaining.length) {
      answer = poses.map(tile => tile.slice());
      return true;
    }
    const sums = possibleWidths(remaining, mask);
    const rows = freeSlabs(0, sums);
    const columns = rows ? freeSlabs(1, sums) : null;
    if (!columns) {
      spanFails++;
      return false;
    }

    let best = null;
    if (propagate) {
      const omitted = new Map();
      const sumsWithout = k => {
        if (!omitted.has(k)) {
          const others = remaining.filter(v => v !== k);
          omitted.set(k, possibleWidths(others, mask & ~(1n << BigInt(k))));
        }
        return omitted.get(k);
      };
      const support = propagate(side, poses, remaining, rows, columns, sumsWithout);
      if (support.impossible) {
        spanFails++;
        return false;
      }
      best = support.best;
    }
    for (let s = 0; s < rows.length; s++) {
      const {y, top, free} = rows[s];
      for (const [left, right] of free) {
        for (const fromRight of [false, true]) {
          for (const fromTop of [false, true]) {
            const cellX = fromRight ? right - 1 : left;
            const adjacent = rows[s + (fromTop ? 1 : -1)];
            if (adjacent && adjacent.free.some(([a,b]) => a <= cellX && cellX < b)) continue;
            const choices = [];
            for (const k of remaining) {
              if (k > right - left) break;
              for (let turn = 0; turn < 2; turn++) {
                const w = k + turn, h = k + 1 - turn;
                const tile = [k, fromRight ? right - w : left, fromTop ? top - h : y, w, h];
                if (w <= right - left && inBounds(tile) && !poses.some(p => overlaps(tile, p))) {
                  choices.push(tile);
                }
              }
            }
            if (!choices.length) {
              cornerFails++;
              return false;
            }
            if (!best || choices.length < best.length) best = choices;
          }
        }
      }
    }
    if (!best) throw new Error("nonempty free cells without any corner");
    best.sort((a, b) => hintDistance(a) - hintDistance(b));
    for (const tile of best) {
      poses.push(tile);
      if (search(remaining.filter(k => k !== tile[0]), mask & ~(1n << BigInt(tile[0])))) return true;
      poses.pop();
      if (cutoff) return false;
    }
    return false;
  }

  const remaining = keys.filter(k => !fixed.has(k));
  const mask = remaining.reduce((v, k) => v | (1n << BigInt(k)), 0n);
  search(remaining, mask);
  return {answer, nodes, cutoff, spanFails, cornerFails};
}
