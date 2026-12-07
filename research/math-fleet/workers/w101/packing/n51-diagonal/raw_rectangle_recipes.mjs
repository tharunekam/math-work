// Reconstruct consecutive-sided rectangle dissections directly from signed
// contact equations, then use their actual coordinates for square refinements.
import { readFileSync } from "node:fs";
import { edgeSystem } from "./signed_squared_square_lifts.mjs";

const read = name => readFileSync(new URL(name, import.meta.url), "utf8");
const readJSON = name => JSON.parse(read(name));
const bit = k => 1n << BigInt(k - 1);

export function validateRectangle(width, height, expected, tiles) {
  const rows = Array(height).fill(0n);
  let mask = 0n;
  for (const [k, x, y, w, h] of tiles) {
    if (![k, x, y, w, h].every(Number.isSafeInteger) || k < 1 || mask & bit(k) ||
        Math.min(w, h) !== k || Math.max(w, h) !== k + 1 ||
        x < 0 || y < 0 || x + w > width || y + h > height) throw Error("tile geometry");
    mask |= bit(k);
    const strip = ((1n << BigInt(w)) - 1n) << BigInt(x);
    for (let row = y; row < y + h; row++) {
      if (rows[row] & strip) throw Error("tile collision");
      rows[row] |= strip;
    }
  }
  const full = (1n << BigInt(width)) - 1n;
  if (mask !== expected || rows.some(r => r !== full)) throw Error("invalid complete witness");
}

// Source rectangles fix contact equalities. Fixing width and height kills
// the remaining uniform scaling direction. The result must be integral.
export function replayRectangle(parent, source, leftSigns, rightSigns, joinedCrossings) {
  const [oldSide, oldTiles] = source;
  const { ids, bound, coord } = edgeSystem(oldSide, oldTiles, joinedCrossings);
  const n = coord.length, half = Math.floor(oldTiles.length / 2);
  const matrix = [];
  function equation(terms, value) {
    const row = Array(n + 1).fill(0n);
    for (const [i, a] of terms) row[i] += BigInt(a);
    row[n] = BigInt(value);
    matrix.push(row);
  }
  for (const [i, value] of [0, 0, parent, parent + 1].entries())
    equation([[bound[i], 1]], value);
  for (let i = 0; i < oldTiles.length; i++) {
    const [l, r, b, t] = ids.slice(4 * i, 4 * i + 4);
    const positive = i < half ? (leftSigns >> i) & 1 : (rightSigns >> (i - half)) & 1;
    equation([[r, 1], [l, -1], [b, 1], [t, -1]], positive ? 1 : -1);
  }
  let previous = 1n;
  for (let i = 0; i < n; i++) {
    let k = i;
    while (k < matrix.length && !matrix[k][i]) k++;
    if (k === matrix.length) throw Error("free contact coordinate");
    [matrix[k], matrix[i]] = [matrix[i], matrix[k]];
    const pivot = matrix[i][i];
    for (let r = i + 1; r < matrix.length; r++) {
      const factor = matrix[r][i];
      for (let c = i + 1; c <= n; c++) {
        const num = pivot * matrix[r][c] - factor * matrix[i][c];
        if (num % previous) throw Error("nonexact determinant");
        matrix[r][c] = num / previous;
      }
      matrix[r][i] = 0n;
    }
    previous = pivot;
  }
  if (matrix.slice(n).some(row => row[n])) throw Error("inconsistent signed contacts");
  const solution = Array(n).fill(0n);
  for (let i = n - 1; i >= 0; i--) {
    let sum = matrix[i][n];
    for (let c = i + 1; c < n; c++) sum -= matrix[i][c] * solution[c];
    if (sum % matrix[i][i]) throw Error("fractional coordinate");
    solution[i] = sum / matrix[i][i];
  }
  return oldTiles.map((_, i) => {
    const [x, right, y, top] = ids.slice(4 * i, 4 * i + 4).map(j => Number(solution[j]));
    return [Math.min(right - x, top - y), x, y, right - x, top - y];
  });
}

export function collectRecipes(direct, signed, sources, prefixes) {
  const byParent = new Map();
  let tests = 0, cells = 0;
  function add(parent, hex, tiles, source) {
    const mask = BigInt("0x" + hex);
    validateRectangle(parent, parent + 1, mask, tiles);
    tests++;
    cells += parent * (parent + 1);
    if (!byParent.has(parent)) byParent.set(parent, new Map());
    const choices = byParent.get(parent);
    if (!choices.has(hex)) choices.set(hex, { parent, mask, hex, tiles, source });
  }
  for (const [parent, hex, tiles] of direct) add(parent, hex, tiles, "direct");
  for (const [key, [index, left, right]] of Object.entries(signed)) {
    const [p, hex] = key.split(":");
    add(Number(p), hex, replayRectangle(Number(p), sources[index], left, right), "signed-" + index);
  }
  for (const {n, side, tiles, source} of prefixes)
    add(side, ((1n << BigInt(n)) - 1n).toString(16), tiles, source);
  return { byParent, tests, cells };
}

export function loadRecipes() {
  const direct = read("./donor-seeds.jsonl").trim().split(/\r?\n/).map(JSON.parse);
  for (const file of ["through29","30-35","36-39","40-43","44"]) {
    const data = readJSON("../n51-cpsat/oblong-refinements-" + file + ".json");
    if (data.catalogue) {
      for (const {k, recipes} of data.catalogue)
        for (const [m, tiles] of recipes) direct.push([k, BigInt(m).toString(16), tiles]);
    } else {
      for (const {parent, donors} of data.parents ?? data.results)
        for (const {mask, placements} of donors) direct.push([parent, BigInt(mask).toString(16), placements]);
    }
  }
  for (const [k,,,hex,tiles] of readJSON("./jandhyala-oblong-donors-248.json").raw_files)
    direct.push([k, hex, tiles]);
  const perfect = read("./perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse);
  const imperfect = readJSON("./imperfect-squared-layouts-13-20.json").seeds.map(({side, squares}) =>
    [side, squares.map(([s, x, y]) => [s, x, y, s, s])]);
  return collectRecipes(direct, readJSON("./squared-square-rectangular-donors-126.json").donors,
    [...perfect, ...imperfect], readJSON("../r121/prefix-dissection-data.json").prefixes);
}

export function refineSquare(tiles, parent, donor) {
  const tile = tiles.find(row => row[0] === parent);
  if (!tile) throw Error("missing parent oblong");
  const [, x, y, w] = tile;
  const children = donor.tiles.map(([k, dx, dy, dw, dh]) =>
    w === parent ? [k, x + dx, y + dy, dw, dh] : [k, x + dy, y + dx, dh, dw]);
  return tiles.filter(row => row !== tile).concat(children);
}
