import {readFileSync} from "node:fs";

function solveStripRectangle(inventory, width, height, budget) {
  const labels = [...inventory].sort((a, b) => b - a);
  if (labels.reduce((sum, k) => sum + k * (k + 1), 0) !== width * height)
    throw Error("Inventory area does not match the rectangle");
  const profile = new Uint16Array(width);
  const path = [], dead = new Set(), spanCache = new Map([[0, 1n]]);
  const limit = (1n << BigInt(Math.max(width, height) + 1)) - 1n;
  let visited = 0, capped = false, answer = null;

  // A boundary segment at the floor of a valley must be a sum of tile widths.
  function spans(mask) {
    if (spanCache.has(mask)) return spanCache.get(mask);
    const bit = mask & -mask, k = labels[31 - Math.clz32(bit)];
    const previous = spans(mask ^ bit);
    const result = (previous | (previous << BigInt(k)) | (previous << BigInt(k + 1))) & limit;
    spanCache.set(mask, result);
    return result;
  }
  const reachable = (bits, n) => Boolean((bits >> BigInt(n)) & 1n);
  function visit(mask) {
    if (!mask) { answer = path.map(p => p.slice(0, 5)); return true; }
    if (++visited > budget) { capped = true; return false; }
    const edges = spans(mask);
    if (!reachable(edges, height - profile[0]) || !reachable(edges, height - profile[width - 1])) return false;
    let preferred = null;
    for (let x = 0; x < width;) {
      const y = profile[x];
      let end = x + 1;
      while (end < width && profile[end] === y) end++;
      const valley = (x === 0 || profile[x - 1] > y) && (end === width || profile[end] > y);
      if (y < height && valley) {
        const gap = end - x, moves = [];
        if (!reachable(edges, gap)) return false;
        for (let remaining = mask; remaining; remaining &= remaining - 1) {
          const bit = remaining & -remaining, i = 31 - Math.clz32(bit), k = labels[i];
          for (let rotation = 0; rotation < 2; rotation++) {
            const w = k + rotation, h = k + 1 - rotation;
            if (w > gap || y + h > height) continue;
            // Rectangle reflections can place the largest corner tile at the origin.
            const corner = (x === 0 || x + w === width) && (y === 0 || y + h === height);
            if (path.length && corner && i < path[0][5]) continue;
            if (reachable(spans(mask ^ bit), gap - w)) moves.push([k, x, y, w, h, i]);
          }
        }
        if (!moves.length) return false;
        if (!preferred || moves.length < preferred.length) preferred = moves;
      }
      x = end;
    }
    const key = mask + "/" + (path[0]?.[5] ?? -1) + "/" + String.fromCharCode(...profile);
    if (dead.has(key)) return false;
    for (const placement of preferred) {
      const [, x, y, w, h, i] = placement;
      profile.fill(y + h, x, x + w);
      path.push(placement);
      if (visit(mask ^ (1 << i))) return true;
      path.pop();
      profile.fill(y, x, x + w);
      if (capped) return false;
    }
    if (dead.size < 50000) dead.add(key);
    return false;
  }
  visit(2 ** labels.length - 1);
  return {visited, capped, answer};
}

function checkRectangle(tiles, expectedLabels, width, height) {
  const used = new Set(), cells = new Uint8Array(width * height);
  for (const [k, x, y, w, h] of tiles) {
    if (used.has(k) || Math.min(w, h) !== k || Math.max(w, h) !== k + 1) throw Error("Invalid inventory");
    if (x < 0 || y < 0 || x + w > width || y + h > height) throw Error("Tile crosses boundary");
    used.add(k);
    for (let v = y; v < y + h; v++)
      for (let u = x; u < x + w; u++)
        if (cells[v * width + u]++) throw Error("Overlapping tiles");
  }
  if (!cells.every(cell => cell === 1) || used.size !== expectedLabels.length || !expectedLabels.every(k => used.has(k))) throw Error("Incomplete rectangle");
}

const panel = JSON.parse(readFileSync(new URL("./panel-99x130.json", import.meta.url), "utf8"));
const labels = panel.unplaced_after_inserting_rectangle;
const areas = new Uint32Array(2 ** labels.length);
for (let mask = 1; mask < areas.length; mask++) {
  const bit = mask & -mask, k = labels[31 - Math.clz32(bit)];
  areas[mask] = areas[mask ^ bit] + k * (k + 1);
}
const select = mask => labels.filter((_, i) => mask & (1 << i));
const all = areas.length - 1;
for (const [w, h, peerWidth, peerHeight] of [[99, 70, 101, 200], [200, 70, 101, 130]]) {
  let assignments = 0, primaryNodes = 0, peerTests = 0, peerNodes = 0;
  for (let mask = 0; mask < areas.length; mask++) {
    if (areas[mask] !== w * h) continue;
    assignments++;
    const primary = solveStripRectangle(select(mask), w, h, 400000);
    primaryNodes += primary.visited;
    if (!primary.answer && !primary.capped) continue;
    peerTests++;
    const peer = solveStripRectangle(select(all ^ mask), peerWidth, peerHeight, 2400000);
    peerNodes += peer.visited;
    if (peer.capped || peer.answer) throw Error("Published strip exclusion no longer reproduced");
  }
  console.log(JSON.stringify({w, h, assignments, primaryNodes, peerTests, peerNodes}));
}
for (const [inventory, w, h] of [[panel.rectangle.labels, 99, 130], [panel.rectangle.labels, 130, 99], [[1,2], 2,4], [[2,3], 3,6], [[5,6],6,12], [[3,4],4,8], [[1,2,3],4,5]]) {
  const result = solveStripRectangle(inventory, w, h, 1000000);
  if (!result.answer) throw Error("Positive control failed");
  checkRectangle(result.answer, inventory, w, h);
}
