import { build, search } from "./seventeen-digit-lifts.mjs";
import { cohort } from "./nineteen-digit-ten-lifts.mjs";

// The input contains s distinct top-residue digits and three further points.
// A pair of opposite equal sides determines an affine relation whenever the
// two diagonals have independent residue directions. Row reduction modulo 101
// supplies a rigorous lower bound on the rational rank of these relations.
function affineRank(points, table, singletonCodes) {
  const size = points.length;
  const digits = points.map(point => [point % 5, Math.floor(point / 25) % 5]);
  const pivots = new Array(size);
  const prime = 101;
  let rank = 0;

  function addRelation(a, d, b, c) {
    const first = table[points[a]][points[b]];
    const second = table[points[a]][points[c]];
    if (!singletonCodes.has(first) || !singletonCodes.has(second)) return;
    if (first !== table[points[c]][points[d]] || second !== table[points[b]][points[d]]) return;
    const ux = digits[d][0] - digits[a][0], uy = digits[d][1] - digits[a][1];
    const vx = digits[b][0] - digits[c][0], vy = digits[b][1] - digits[c][1];
    if ((ux * vy - uy * vx) % 5 === 0) return;

    const row = new Int16Array(size);
    row[a] = row[d] = 1;
    row[b] = row[c] = prime - 1;
    for (let j = 0; j < size; j++) {
      const value = row[j];
      if (!value) continue;
      if (!pivots[j]) {
        let inverse = 1;
        while (inverse * value % prime !== 1) inverse++;
        for (let i = j; i < size; i++) row[i] = row[i] * inverse % prime;
        pivots[j] = row;
        rank++;
        return;
      }
      for (let i = j; i < size; i++) {
        row[i] = (row[i] + prime * prime - value * pivots[j][i]) % prime;
      }
    }
  }
  for (let a = 0; a < size; a++) for (let b = 0; b < a; b++)
    for (let c = 0; c < b; c++) for (let d = 0; d < c; d++) {
      addRelation(a,b,c,d);
      addRelation(a,c,b,d);
      addRelation(a,d,b,c);
      if (rank >= size - 2) return rank;
    }
  return rank;
}

function additionalPairs(counts, hues, threshold) {
  if (counts.length > hues || !counts.length) return Infinity;
  function distribute(index, remaining) {
    if (index === counts.length) return remaining === 0 ? 0 : Infinity;
    let best = Infinity;
    const remainingCodes = counts.length - index - 1;
    for (let parts = 1; parts <= remaining - remainingCodes; parts++) {
      const deficit = Math.max(0, parts * threshold - counts[index]);
      best = Math.min(best, deficit + distribute(index + 1, remaining - parts));
    }
    return best;
  }
  return distribute(0, hues);
}

function verify(size, mode, budget) {
  const table = build(mode);
  const padding = cohort(budget, size, mode);
  const stats = {nodes: 0};
  const receipt = {size, mode, budget, portfolios: padding.broad.palettes, portfolioNodes: padding.broad.nodes,
    feasible: padding.feasible.length, visits: 0, coarseSurvivors: 0,
    impossibleByRank: 0, impossibleByPlacement: 0, survivors: 0, minSufficientRank: null};
  const threshold = size + 4;
  const extraLimit = 21;

  function inspect(points) {
    receipt.visits++;
    const frequencies = new Uint16Array(25);
    for (let i = 0; i < size; i++) for (let j = 0; j < i; j++) {
      frequencies[table[points[i]][points[j]]]++;
    }
    const banks = [1,2,3,4].map(h => [h,h+5,h+10,h+15,h+20].filter(k => frequencies[k]));
    const costs = banks.map((codes,h) => {
      const counts = codes.map(k => frequencies[k]);
      return [additionalPairs(counts,2,threshold),budget[h+1] === 3 ? additionalPairs(counts,3,threshold) : Infinity];
    });
    if (costs.some(([two,three]) => Math.min(two,three) > extraLimit) ||
        costs.every(([,three]) => three > extraLimit)) return;
    receipt.coarseSurvivors++;

    const singletonCodes = new Set();
    for (let h = 0; h < 4; h++) {
      if (banks[h].length === 3 || (banks[h].length === 2 && costs[h][1] > extraLimit))
        for (const code of banks[h]) singletonCodes.add(code);
    }
    const rank = affineRank(points,table,singletonCodes);
    if (rank >= size - 2) {
      receipt.impossibleByRank++;
      receipt.minSufficientRank = Math.min(receipt.minSufficientRank ?? Infinity,rank);
      return;
    }

    const digits = points.map(point => [point % 5, Math.floor(point / 25) % 5]);
    const norms = digits.map(([x,y]) => digits.map(([u,v]) => ((x-u)**2 + 2*(y-v)**2) % 5));
    const degree = norms.map(row => [1,2,3,4].map(h => row.filter(k => k === h).length));
    // Distinct extra choices follow from the diameter-triangle obstruction.
    for (let c = 2; c < size; c++) for (let b = 1; b < c; b++) for (let a = 0; a < b; a++) {
      const capacity = degree[a].map((count,h) => count + degree[b][h] + degree[c][h]);
      for (const k of [norms[a][b],norms[a][c],norms[b][c]]) capacity[k-1]++;
      if (costs.every(([two,three],h) => Math.min(two,three) <= capacity[h]) &&
          costs.some(([,three],h) => three <= capacity[h])) {
        receipt.survivors++;
        return;
      }
    }
    receipt.impossibleByPlacement++;
  }
  const condition = mode === "ring" ? "any" : "nonaffine";
  for (const {palette} of padding.feasible) search(table,mode,palette,condition,stats,size,null,null,inspect);
  receipt.cliqueNodes = stats.nodes;
  if (receipt.portfolios !== 6000 || (size >= 23 && receipt.visits === 0)) throw Error("Incomplete chart census");
  return receipt;
}
const size = Number(process.argv[2]), mode = process.argv[3];
if (!Number.isInteger(size) || size < 19 || size > 25 || !["ring","tangent"].includes(mode))
  throw Error("Specify 19 through 25 distinct digits and a ring or tangent chart");
const budget = size <= 22 ? [0,3,2,2,2] : [0,3,3,3,3];
const receipt = verify(size,mode,budget);
console.log(JSON.stringify(receipt,null,2));
if (receipt.survivors) process.exitCode = 1;
