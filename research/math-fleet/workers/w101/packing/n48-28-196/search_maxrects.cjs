"use strict";

/** Deterministic maximal-free-rectangle search for one fixed rectangle inventory. */
function randomGenerator(seed) {
  let state = seed >>> 0;
  return function random() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return (state >>> 0) / 4294967296;
  };
}

function contains(outer, inner) {
  return outer.x <= inner.x && outer.y <= inner.y &&
    inner.x + inner.width <= outer.x + outer.width &&
    inner.y + inner.height <= outer.y + outer.height;
}

function splitFreeRectangles(free, piece) {
  const next = [];
  for (const rectangle of free) {
    const right = rectangle.x + rectangle.width;
    const top = rectangle.y + rectangle.height;
    const pieceRight = piece.x + piece.width;
    const pieceTop = piece.y + piece.height;
    if (piece.x >= right || pieceRight <= rectangle.x ||
        piece.y >= top || pieceTop <= rectangle.y) {
      next.push(rectangle);
      continue;
    }
    if (piece.x > rectangle.x) {
      next.push({...rectangle, width: piece.x - rectangle.x});
    }
    if (pieceRight < right) {
      next.push({...rectangle, x: pieceRight, width: right - pieceRight});
    }
    if (piece.y > rectangle.y) {
      next.push({...rectangle, height: piece.y - rectangle.y});
    }
    if (pieceTop < top) {
      next.push({...rectangle, y: pieceTop, height: top - pieceTop});
    }
  }
  return next.filter((rectangle, i) => !next.some((other, j) =>
    i !== j && contains(other, rectangle) &&
    (j < i || !contains(rectangle, other))));
}

function contactLength(piece, placed, side) {
  let contact = 0;
  if (piece.x === 0 || piece.x + piece.width === side) contact += piece.height;
  if (piece.y === 0 || piece.y + piece.height === side) contact += piece.width;
  for (const other of placed) {
    if (piece.x === other.x + other.width || piece.x + piece.width === other.x) {
      contact += Math.max(0, Math.min(piece.y + piece.height, other.y + other.height) -
        Math.max(piece.y, other.y));
    }
    if (piece.y === other.y + other.height || piece.y + piece.height === other.y) {
      contact += Math.max(0, Math.min(piece.x + piece.width, other.x + other.width) -
        Math.max(piece.x, other.x));
    }
  }
  return contact;
}

function longerSide(k, tileKind) {
  if (tileKind === "domino") return 2 * k;
  if (tileKind === "oblong") return k + 1;
  throw Error("Unknown rectangle family");
}

function verify(tiles, side, pieces, complete = false, tileKind = "oblong") {
  const allowed = new Set(tiles);
  const seen = new Set();
  const rows = Array(side).fill(0n);
  let area = 0;
  for (const piece of pieces) {
    const {k, x, y, width, height} = piece;
    if (![k, x, y, width, height].every(Number.isSafeInteger) ||
        !allowed.has(k) || seen.has(k) ||
        Math.min(width, height) !== k || Math.max(width, height) !== longerSide(k, tileKind) ||
        x < 0 || y < 0 || x + width > side || y + height > side) {
      throw Error("Invalid integral " + tileKind + " placement");
    }
    seen.add(k);
    const mask = ((1n << BigInt(width)) - 1n) << BigInt(x);
    for (let row = y; row < y + height; row++) {
      if ((rows[row] & mask) !== 0n) throw Error("Overlapping " + tileKind + " placements");
      rows[row] |= mask;
    }
    area += width * height;
  }
  if (complete) {
    const full = (1n << BigInt(side)) - 1n;
    if (seen.size !== allowed.size || rows.some(row => row !== full)) {
      throw Error("Incomplete inventory or board coverage");
    }
  }
  return area;
}

function compareCandidates(a, b) {
  return a.primary - b.primary || a.secondary - b.secondary ||
    a.tie - b.tie || a.piece.width - b.piece.width;
}

function pack(tiles, side, genome, fixed = [], tileKind = "oblong") {
  let free = [{x: 0, y: 0, width: side, height: side}];
  const pieces = fixed.slice();
  const fixedLabels = new Set();
  let area = fixed.length ? verify(tiles, side, fixed, false, tileKind) : 0;
  for (const piece of fixed) {
    fixedLabels.add(piece.k);
    free = splitFreeRectangles(free, piece);
  }
  for (const k of genome.order) {
    if (fixedLabels.has(k)) continue;
    const candidatesByPlacement = new Map();
    const longer = longerSide(k, tileKind);
    for (const rectangle of free) {
      for (const [width, height] of [[k, longer], [longer, k]]) {
        if (width > rectangle.width || height > rectangle.height) continue;
        const spareWidth = rectangle.width - width;
        const spareHeight = rectangle.height - height;
        const short = Math.min(spareWidth, spareHeight);
        const long = Math.max(spareWidth, spareHeight);
        const waste = rectangle.width * rectangle.height - width * height;
        for (const x of [rectangle.x, rectangle.x + spareWidth]) {
          for (const y of [rectangle.y, rectangle.y + spareHeight]) {
            const key = [x, y, width, height].join(",");
            const piece = {k, x, y, width, height};
            let primary;
            if (genome.mode === 0) primary = short * side + long;
            else if (genome.mode === 1) primary = waste * side + short;
            else if (genome.mode === 2) primary = (y + height) * side + x;
            else primary = -contactLength(piece, pieces, side);
            const candidate = {piece, primary, secondary: waste, tie: y * side + x};
            const previous = candidatesByPlacement.get(key);
            if (!previous || compareCandidates(candidate, previous) < 0) {
              candidatesByPlacement.set(key, candidate);
            }
          }
        }
      }
    }
    const candidates = [...candidatesByPlacement.values()];
    if (candidates.length === 0) continue;
    candidates.sort(compareCandidates);
    const rank = Math.min(genome.choices[k] || 0, candidates.length - 1);
    const piece = candidates[rank].piece;
    pieces.push(piece);
    area += piece.width * piece.height;
    free = splitFreeRectangles(free, piece);
  }
  return {pieces, area, missing: tiles.filter(k => !pieces.some(piece => piece.k === k)),
    free_rectangles: free.length};
}

function copyGenome(genome) {
  return {order: genome.order.slice(), choices: genome.choices.slice(), mode: genome.mode};
}

function mutate(genome, random) {
  const result = copyGenome(genome);
  const count = result.order.length;
  const first = Math.floor(random() * count);
  const second = Math.floor(random() * count);
  const operation = random();
  if (operation < 0.6) {
    [result.order[first], result.order[second]] = [result.order[second], result.order[first]];
  } else if (operation < 0.85) {
    const [tile] = result.order.splice(first, 1);
    result.order.splice(second, 0, tile);
  } else {
    result.choices[result.order[first]] = Math.floor(random() * 3);
  }
  if (random() < 0.04) result.mode = Math.floor(random() * 4);
  return result;
}

function search(tiles, side, iterations, seed, prior = null, tileKind = "oblong") {
  if (new Set(tiles).size !== tiles.length ||
      tiles.some(k => !Number.isSafeInteger(k) || k < 1 || k >= side)) {
    throw Error("Invalid search inventory");
  }
  if (tiles.reduce((area, k) => area + k * longerSide(k, tileKind), 0) !== side * side) {
    throw Error("The exact search inventory has the wrong total area");
  }
  if (prior && (prior.order.length !== tiles.length ||
      prior.order.slice().sort((a, b) => a - b).join(",") !==
      tiles.slice().sort((a, b) => a - b).join(","))) {
    throw Error("The prior order differs from the tile inventory");
  }
  const random = randomGenerator(seed);
  let current = prior ? copyGenome(prior) :
    {order: tiles.slice().sort((a, b) => b - a), choices: [], mode: 0};
  let currentPacking = pack(tiles, side, current, [], tileKind);
  let best = {genome: copyGenome(current), ...currentPacking, iteration: 0};
  const improvements = [];
  const total = side * side;
  for (let iteration = 1; iteration <= iterations && best.area < total; iteration++) {
    if (iteration % 600 === 0) {
      current = copyGenome(best.genome);
      for (let j = 0; j < 12; j++) current = mutate(current, random);
      currentPacking = pack(tiles, side, current, [], tileKind);
    }
    const next = mutate(current, random);
    const nextPacking = pack(tiles, side, next, [], tileKind);
    const gain = nextPacking.area - currentPacking.area +
      (nextPacking.pieces.length - currentPacking.pieces.length) / (tiles.length + 1);
    const temperature = 500 * Math.pow(0.01, (iteration % 600) / 600);
    if (gain >= 0 || random() < Math.exp(gain / temperature)) {
      current = next;
      currentPacking = nextPacking;
    }
    if (nextPacking.area > best.area ||
        (nextPacking.area === best.area && nextPacking.pieces.length > best.pieces.length)) {
      verify(tiles, side, nextPacking.pieces, nextPacking.area === total, tileKind);
      best = {genome: copyGenome(next), ...nextPacking, iteration};
      improvements.push({iteration, area: best.area, placed: best.pieces.length});
    }
  }
  verify(tiles, side, best.pieces, best.area === total, tileKind);
  return {method: "MaxRects with deterministic order and placement diversification",
    seed, iterations, side, tiles, status: best.area === total ? "WITNESS" : "PARTIAL",
    ...best, improvements};
}

function controls() {
  const small = pack([1, 3], 4, {order: [3, 1], choices: [], mode: 0});
  if (verify([1, 3], 4, small.pieces) !== 14) throw Error("Simple packing control failed");
  try {
    verify([1, 3], 4, [...small.pieces, small.pieces[0]]);
    throw Error("Duplicate placement was accepted");
  } catch (error) {
    if (error.message === "Duplicate placement was accepted") throw error;
  }
  const witness = [[9, 0, 0, 9, 10], [7, 9, 0, 7, 8], [2, 9, 8, 3, 2],
    [4, 12, 8, 4, 5], [6, 0, 10, 7, 6], [5, 7, 10, 5, 6], [3, 12, 13, 4, 3]]
    .map(([k, x, y, width, height]) => ({k, x, y, width, height}));
  if (verify([2, 3, 4, 5, 6, 7, 9], 16, witness, true) !== 256) {
    throw Error("Recaman witness validation failed");
  }
  const recovered = search([2, 3, 4, 5, 6, 7, 9], 16, 1000, 314229);
  if (recovered.status !== "WITNESS") throw Error("Known packing recovery failed");
  return {simple_packing: true, duplicate_rejection: true, recaman_witness: true,
    recaman_recovered: true, recovery_iteration: recovered.iteration};
}

module.exports = {controls, search, pack, verify, randomGenerator, longerSide};

if (require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const [caseText, iterationsText, seedText, output] = process.argv.slice(2);
  const index = Number(caseText), iterations = Number(iterationsText), seed = Number(seedText);
  if (!Number.isInteger(index) || index < 0 || index > 6 ||
      !Number.isInteger(iterations) || iterations < 1 || !Number.isInteger(seed) || !output) {
    throw Error("Usage: node search_maxrects.cjs CASE ITERATIONS SEED OUTPUT");
  }
  const data = JSON.parse(fs.readFileSync(path.join(__dirname, "cases.json"), "utf8"));
  const selected = data.cases[index];
  const result = search(selected.remaining_square.labels, 196, iterations, seed);
  const report = {controls: controls(), first_square: selected.first_square, ...result};
  fs.writeFileSync(output, JSON.stringify(report, null, 2) + "\n");
  console.log(JSON.stringify({case: index, status: result.status, area: result.area,
    placed: result.pieces.length, missing: result.missing}));
}
