"use strict";
const {pack, verify, randomGenerator, longerSide} = require("./search_maxrects.cjs");

function intersects(a, b) {
  return a.x < b.x + b.width && b.x < a.x + a.width &&
    a.y < b.y + b.height && b.y < a.y + a.height;
}

function alignedCoordinates(pieces, side, span, axis) {
  const dimension = axis === "x" ? "width" : "height";
  const values = new Set([0, side - span]);
  for (const piece of pieces) {
    const start = piece[axis], end = start + piece[dimension];
    for (const value of [start, end, start - span, end - span]) {
      if (value >= 0 && value + span <= side) values.add(value);
    }
  }
  return [...values];
}

function ejectionSites(pieces, side, k, random, tileKind) {
  const options = [];
  const longer = longerSide(k, tileKind);
  for (const [width, height] of [[k, longer], [longer, k]]) {
    const xs = alignedCoordinates(pieces, side, width, "x");
    const ys = alignedCoordinates(pieces, side, height, "y");
    // Include every board corner, align with the present tiling, and diversify
    // a bounded sample of other edge-coordinate pairs on each iteration.
    const pairs = [[0, 0], [0, side - height], [side - width, 0], [side - width, side - height]];
    for (let i = 0; i < 100; i++) {
      pairs.push([xs[Math.floor(random() * xs.length)], ys[Math.floor(random() * ys.length)]]);
    }
    for (const piece of pieces) {
      for (const x of [piece.x, piece.x + piece.width - width]) {
        for (const y of [piece.y, piece.y + piece.height - height]) {
          if (x >= 0 && x + width <= side && y >= 0 && y + height <= side) pairs.push([x, y]);
        }
      }
    }
    const seen = new Set();
    for (const [x, y] of pairs) {
      const key = x * (side + 1) + y;
      if (seen.has(key)) continue;
      seen.add(key);
      const candidate = {k, x, y, width, height};
      const ejected = pieces.filter(piece => intersects(piece, candidate));
      if (ejected.length > 5) continue;
      const area = ejected.reduce((sum, piece) => sum + piece.width * piece.height, 0);
      options.push({candidate, ejected, area, tie: random()});
    }
  }
  options.sort((a, b) => a.area - b.area || a.ejected.length - b.ejected.length || a.tie - b.tie);
  return options;
}

function repair(initial, iterations, seed, tileKind = "oblong") {
  const {tiles, side} = initial;
  const random = randomGenerator(seed);
  const checked = verify(tiles, side, initial.pieces, false, tileKind);
  if (checked !== initial.area) throw Error("Initial occupied area differs from its coordinates");
  const initialOrder = tiles.slice().sort((a, b) => b - a);
  let current = pack(tiles, side, {order: initialOrder, choices: [], mode: 0}, initial.pieces, tileKind);
  let best = current;
  const improvements = [];
  if (best.area > checked) {
    improvements.push({iteration: 0, area: best.area, placed: best.pieces.length});
  }
  for (let iteration = 1; iteration <= iterations && best.area < side * side; iteration++) {
    if (iteration % 100 === 0) current = best;
    const missing = tiles.filter(k => !current.pieces.some(piece => piece.k === k));
    const picked = missing[Math.floor(random() * missing.length)];
    const sites = ejectionSites(current.pieces, side, picked, random, tileKind);
    if (!sites.length) continue;
    const rank = sites[0].ejected.length === 0 ? 0 :
      Math.floor(Math.pow(random(), 2) * Math.min(sites.length, 35));
    const {candidate, ejected} = sites[rank];
    const removed = new Set(ejected.map(piece => piece.k));
    const keep = current.pieces.filter(piece => !removed.has(piece.k));
    if (keep.length && random() < 0.28) {
      const neighbor = keep.map((piece, index) => {
        const dx = Math.max(piece.x - candidate.x - candidate.width,
          candidate.x - piece.x - piece.width, 0);
        const dy = Math.max(piece.y - candidate.y - candidate.height,
          candidate.y - piece.y - piece.height, 0);
        return {index, score: dx + dy + random() * 12};
      }).sort((a, b) => a.score - b.score)[0];
      keep.splice(neighbor.index, 1);
    }
    keep.push(candidate);
    const order = tiles.map(k => ({k, key: k + random() * 20}))
      .sort((a, b) => b.key - a.key).map(item => item.k);
    const genome = {order, choices: [], mode: Math.floor(random() * 4)};
    const next = pack(tiles, side, genome, keep, tileKind);
    const gain = next.area - current.area +
      (next.pieces.length - current.pieces.length) / (tiles.length + 1);
    const temperature = 180 * Math.pow(0.04, (iteration % 100) / 100);
    if (gain >= 0 || random() < Math.exp(gain / temperature)) current = next;
    if (next.area > best.area || (next.area === best.area && next.pieces.length > best.pieces.length)) {
      verify(tiles, side, next.pieces, next.area === side * side, tileKind);
      best = next;
      improvements.push({iteration, area: best.area, placed: best.pieces.length});
    }
  }
  const complete = best.area === side * side;
  verify(tiles, side, best.pieces, complete, tileKind);
  return {tiles, side, seed, iterations, area: best.area, pieces: best.pieces,
    missing: tiles.filter(k => !best.pieces.some(piece => piece.k === k)),
    improvements, status: complete ? "WITNESS" : "PARTIAL"};
}

module.exports = {repair};
if (require.main === module) {
  const fs = require("node:fs");
  const [input, indexText, iterationsText, seedText, output] = process.argv.slice(2);
  const index = Number(indexText), iterations = Number(iterationsText), seed = Number(seedText);
  if (!input || !output || !Number.isInteger(index) || index < 0 || index > 6 ||
      !Number.isInteger(iterations) || iterations < 1 || !Number.isInteger(seed)) {
    throw Error("Usage: node repair_maxrects.cjs INPUT CASE ITERATIONS SEED OUTPUT");
  }
  const report = JSON.parse(fs.readFileSync(input, "utf8"));
  const initial = report.results[index];
  const result = {...repair(initial, iterations, seed), first_mask: initial.first_mask};
  fs.writeFileSync(output, JSON.stringify(result, null, 2) + "\n");
  console.log(JSON.stringify({status: result.status, area: result.area, missing: result.missing}));
}
