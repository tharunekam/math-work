import fs from "node:fs";

export async function fillDominoBoard(fixed, available, side, options = {}) {
  const masks = Array.from({length: side + 1}, (_, width) =>
    (1n << BigInt(width)) - 1n);
  const fullRow = masks[side];
  const freeRows = Array(side).fill(fullRow);
  const bitPositions = new Map(Array.from({length: side}, (_, x) =>
    [1n << BigInt(x), x]));
  const candidates = [...new Set(available)].sort((a, b) => b - a);
  const used = new Set();
  const placed = [];
  const inventories = new Set();
  const reachableInventories = new Map();
  let usedMask = 0n;
  let cacheHits = 0;
  const solutions = [];
  const nodeLimit = options.nodeLimit ?? 1000000;
  const solutionLimit = options.solutionLimit ?? 1;
  const lengthMask = (1n << BigInt(side + 1)) - 1n;
  let remainingArea = side * side;
  let nodes = 0;
  let budgetExhausted = false;
  let areaPrunes = 0;
  let lengthPrunes = 0;

  function toggle(tile, removing) {
    const [, x, y, width, height] = tile;
    const bits = masks[width] << BigInt(x);
    for (let row = y; row < y + height; row++) {
      if (removing && (freeRows[row] & bits) !== bits)
        throw Error("overlapping fixed or chosen tiles");
      freeRows[row] ^= bits;
    }
    remainingArea += (removing ? -1 : 1) * width * height;
  }

  for (const tile of fixed) {
    const [scale, x, y, width, height] = tile;
    if (!tile.every(Number.isSafeInteger) || scale < 1 || x < 0 || y < 0 ||
        x + width > side || y + height > side ||
        !((width === scale && height === 2 * scale) ||
          (height === scale && width === 2 * scale)) || used.has(scale))
      throw Error("invalid fixed domino");
    toggle(tile, true);
    used.add(scale);
    usedMask |= 1n << BigInt(scale);
  }
  if (candidates.some(scale => !Number.isSafeInteger(scale) || scale < 1 ||
      used.has(scale)))
    throw Error("invalid available scale");

  // Every remaining tile contributes twice a square to the uncovered area.
  // Its intersection with a horizontal row has width scale or twice scale.
  function passesNecessaryConditions() {
    if (remainingArea % 2) return false;
    let lengths;
    const cached = reachableInventories.get(usedMask);
    if (cached !== undefined) {
      cacheHits++;
      if (cached === 0n) {
        areaPrunes++;
        return false;
      }
      lengths = cached;
    } else {
      let areas = 1n;
      lengths = 1n;
      const areaMask = (1n << BigInt(remainingArea / 2 + 1)) - 1n;
      for (const scale of candidates) {
        if (used.has(scale)) continue;
        areas = (areas | (areas << BigInt(scale * scale))) & areaMask;
        lengths = (lengths | (lengths << BigInt(scale)) |
          (lengths << BigInt(2 * scale))) & lengthMask;
      }
      if (!(areas & (1n << BigInt(remainingArea / 2)))) {
        areaPrunes++;
        reachableInventories.set(usedMask, 0n);
        return false;
      }
      reachableInventories.set(usedMask, lengths);
    }
    const checkedLengths = new Set();
    for (const row of new Set(freeRows)) {
      for (const interval of row.toString(2).matchAll(/1+/g)) {
        const width = interval[0].length;
        if (checkedLengths.has(width)) continue;
        checkedLengths.add(width);
        if (!(lengths & (1n << BigInt(width)))) {
          lengthPrunes++;
          return false;
        }
      }
    }
    return true;
  }

  function placementsAt(x, y, right, top, limit) {
    const result = [];
    for (const scale of candidates) {
      if (used.has(scale) || 2 * scale * scale > remainingArea) continue;
      for (const width of [scale, 2 * scale]) {
        const height = 2 * scale * scale / width;
        const left = right ? x - width + 1 : x;
        const bottom = top ? y - height + 1 : y;
        if (left < 0 || bottom < 0 || left + width > side ||
            bottom + height > side) continue;
        const bits = masks[width] << BigInt(left);
        let fits = true;
        for (let row = bottom; row < bottom + height; row++) {
          if ((freeRows[row] & bits) !== bits) {
            fits = false;
            break;
          }
        }
        if (!fits) continue;
        result.push([scale, left, bottom, width, height]);
        if (result.length >= limit) return result;
      }
    }
    return result;
  }

  async function search() {
    if (++nodes > nodeLimit) {
      budgetExhausted = true;
      return true;
    }
    if (options.onProgress && nodes % 20000 === 0)
      await options.onProgress({nodes, areaPrunes, lengthPrunes});
    if (remainingArea === 0) {
      const signature = placed.map(tile => tile[0]).sort((a, b) => a - b).join(",");
      if (!inventories.has(signature)) {
        inventories.add(signature);
        solutions.push(placed.map(tile => tile.slice()));
      }
      return solutions.length >= solutionLimit;
    }
    if (!passesNecessaryConditions()) return false;

    let best;
    for (let y = 0; y < side; y++) {
      if (!freeRows[y]) continue;
      for (let top = 0; top < 2; top++) {
        const blocked = top ?
          (y === side - 1 ? fullRow : fullRow ^ freeRows[y + 1]) :
          (y === 0 ? fullRow : fullRow ^ freeRows[y - 1]);
        const verticalCorners = freeRows[y] & blocked;
        for (let right = 0; right < 2; right++) {
          const neighbors = right ? freeRows[y] >> 1n : freeRows[y] << 1n;
          let corners = verticalCorners & ~neighbors;
          while (corners) {
            const bit = corners & -corners;
            corners ^= bit;
            const options = placementsAt(bitPositions.get(bit), y, right, top,
              best?.length ?? 1000);
            if (options.length === 0) return false;
            if (!best || options.length < best.length) best = options;
          }
        }
      }
    }
    if (!best) throw Error("uncovered region has no convex corner");
    for (const tile of best) {
      used.add(tile[0]);
      usedMask |= 1n << BigInt(tile[0]);
      toggle(tile, true);
      placed.push(tile);
      if (await search()) return true;
      placed.pop();
      toggle(tile, false);
      used.delete(tile[0]);
      usedMask ^= 1n << BigInt(tile[0]);
    }
    return false;
  }

  await search();
  return {solutions, nodes, budgetExhausted, areaPrunes, lengthPrunes,
    cacheHits, cachedInventories: reachableInventories.size};
}

if (process.argv[1]?.endsWith("domino-prefix24-pruned.mjs")) {
  const anchor = Number(process.argv[2] ?? 24);
  const nodeLimit = Number(process.argv[3] ?? 1500000);
  if (!Number.isSafeInteger(anchor) || anchor < 1 || anchor > 24 ||
      !Number.isSafeInteger(nodeLimit) || nodeLimit < 1)
    throw Error("expected anchor 1..24 and positive integer node limit");
  const fixed = [[anchor, 0, 0, anchor, 2 * anchor]];
  const available = Array.from({length: 24}, (_, i) => i + 1)
    .filter(scale => scale !== anchor);
  const result = await fillDominoBoard(fixed, available, 70, {nodeLimit});
  fs.writeFileSync(process.argv[4] ?? "domino-prefix24-result.json",
    JSON.stringify({anchor, side: 70, nodeLimit, ...result}, null, 2) + "\n");
}
