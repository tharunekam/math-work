import {readFileSync} from "node:fs";

const j = 17;
const scales = Array.from({length: 33}, (_, i) => i + 1).filter(k => k !== j);
const totalArea = (16 * j ** 3 - j) / 3;
const exceptionalArea = 6 * j ** 2 - j;
const atlasPath = "../n51-diagonal/consecutive-domino-prefixes-through-34.json";
const atlas = JSON.parse(readFileSync(new URL(atlasPath, import.meta.url), "utf8"));
const smallSquares = atlas.stdout.split("\n").filter(line => line.startsWith("square ")).map(line => {
  const [, , side, ...placements] = line.split(" ");
  return {side: Number(side), scales: placements.map(tile => Number(tile.split(",")[0]))};
});
if (smallSquares.length !== 6 || !smallSquares.every(square => square.scales.includes(2))) {
  throw Error("Unexpected scale-32 atlas");
}
const usableSmall = smallSquares.filter(square => !square.scales.includes(j));

function sideTuples(count) {
  const tuples = [];
  for (let exceptional = 2 * j; exceptional ** 2 < totalArea; exceptional++) {
    const remaining = totalArea - exceptional ** 2;
    if (remaining % 4 || exceptional ** 2 < exceptionalArea) continue;
    function ordinary(sides, area, nextSide) {
      const left = count - sides.length;
      if (!left) {
        if (area === 0) tuples.push([...sides, exceptional]);
        return;
      }
      for (let s = nextSide; left * s ** 2 <= area; s += 2) {
        ordinary([...sides, s], area - s ** 2, s);
      }
    }
    ordinary([], remaining, 18);
  }
  return tuples;
}

// Bit k records a subset of exactly k scales with the specified sum of squares.
function minimumCount(side, target, required, excluded, minimum = 0) {
  if (required.some(k => 2 * k > side)) return Infinity;
  const options = scales.filter(k => 2 * k <= side && !required.includes(k) && !excluded.includes(k));
  const residual = target - required.reduce((sum, k) => sum + k * k, 0);
  if (residual < 0) return Infinity;
  const counts = new Uint32Array(residual + 1);
  counts[0] = 1;
  for (const k of options) {
    for (let a = residual; a >= k * k; a--) counts[a] |= counts[a - k * k] << 1;
  }
  for (let n = 0; n <= 31; n++) {
    if (n + required.length >= minimum && ((counts[residual] >>> n) & 1)) return n + required.length;
  }
  if (options.length === 32 && options.reduce((sum, k) => sum + k * k, 0) === residual) {
    return 32 + required.length;
  }
  return Infinity;
}

const byCount = [1, 2, 3].map(sideTuples);
const ordinaryBounds = new Map(), exceptionalBounds = new Map();
function eligible(tuple) {
  const exceptional = tuple.at(-1);
  const ordinary = tuple.slice(0, -1);
  if (!exceptionalBounds.has(exceptional)) {
    exceptionalBounds.set(exceptional, minimumCount(exceptional, (exceptional ** 2 - exceptionalArea) / 2, [], []));
  }
  const minE = exceptionalBounds.get(exceptional);
  let minOrdinary = Infinity;
  function choose(i, assigned, used33, usedSmall) {
    if (assigned + minE > scales.length) return;
    if (i === ordinary.length) {
      minOrdinary = Math.min(minOrdinary, assigned);
      return;
    }
    const s = ordinary[i], target = s ** 2 / 2;
    if (!ordinaryBounds.has(s)) {
      ordinaryBounds.set(s, {
        large: minimumCount(s, target, [], [33], 11),
        with33: minimumCount(s, target, [33], []),
        small: usableSmall.filter(square => square.side === s)
      });
    }
    const bounds = ordinaryBounds.get(s);
    choose(i + 1, assigned + bounds.large, used33, usedSmall);
    if (!used33) choose(i + 1, assigned + bounds.with33, true, usedSmall);
    if (!usedSmall) {
      for (const square of bounds.small) choose(i + 1, assigned + square.scales.length, used33, true);
    }
  }
  choose(0, 0, false, false);
  return Number.isFinite(minOrdinary) ? {tuple, minE, maxE: scales.length - minOrdinary} : null;
}

const surviving = byCount.map(tuples => tuples.map(eligible).filter(Boolean));
const report = {
  prefix: 67, normalizedArea: totalArea, exceptionalArea, ordinaryScales: scales,
  tuplesBeforeInventory: byCount.map(tuples => tuples.length),
  tuplesAfterInventory: surviving.map(tuples => tuples.length),
  surviving
};
console.log(JSON.stringify(report, null, 2));
