"use strict";

function popcount(value) {
  let count = 0;
  while (value) {
    value &= value - 1;
    count++;
  }
  return count;
}

function cuts(points, rank) {
  const byMask = new Map();
  for (let form = 1; form < (1 << rank); form++) {
    const halves = [[], []];
    for (const x of points) halves[popcount(x & form) % 2].push(x);
    if (!halves[0].length || !halves[1].length) continue;
    for (const side of [0, 1]) byMask.set(halves[side].join(","), [halves[side], halves[1-side]]);
  }
  return [...byMask.values()];
}

function allOrders(points, rank) {
  if (points.length === 1) return [points];
  const result = [];
  for (const [left, right] of cuts(points, rank)) {
    const leftOrders = allOrders(left, rank);
    const rightOrders = allOrders(right, rank);
    for (const a of leftOrders) for (const b of rightOrders) result.push([...a, ...b]);
  }
  return result;
}

let seed = 0x7c00325e;
function random32() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed >>> 0;
}

function sampleOrder(points, rank) {
  if (points.length === 1) return points;
  const choices = cuts(points, rank);
  const [left, right] = choices[random32() % choices.length];
  return [...sampleOrder(left, rank), ...sampleOrder(right, rank)];
}

function cliqueScore(order, weights) {
  const n = weights.length;
  const rank = Array(order.length);
  order.forEach((v, i) => rank[v] = i);
  const directions = Array.from({length:n}, (_,i) => i === n-1 ? 0 : 1 << i);
  let score = 0;
  for (const v of order) {
    let best = 0;
    for (let subset = 1; subset < 1 << n; subset++) {
      let weight = 0;
      let clique = true;
      for (let i = 0; i < n && clique; i++) if (subset & (1 << i)) {
        weight += weights[i];
        for (let j = 0; j < i; j++) if (subset & (1 << j)) {
          if (rank[v ^ directions[i] ^ directions[j]] >= rank[v]) {
            clique = false;
            break;
          }
        }
      }
      if (clique) best = Math.max(best, weight);
    }
    score += best;
  }
  return score;
}

function verifyAffineOrders() {
  const rows = [];
  for (let n = 1; n <= 8; n++) {
    const rank = n-1;
    const points = Array.from({length:1 << rank}, (_,i) => i);
    const orders = rank <= 3 ? allOrders(points, rank) :
      Array.from({length:32}, () => sampleOrder(points, rank));
    const uniform = Array(n).fill(1);
    let maxUniform = 0;
    for (const order of orders) {
      for (const weights of [uniform, Array.from({length:n}, () => random32() % 11)]) {
        const twiceBound = points.length * (weights.reduce((x,y) => x+y, 0) + Math.max(...weights));
        const score = cliqueScore(order, weights);
        if (2 * score > twiceBound) throw new Error("affine bound failed");
        if (weights === uniform) maxUniform = Math.max(maxUniform, score);
      }
    }
    // In the numeric order the zero label has least priority. Give it a largest weight.
    const sharpWeights = Array.from({length:n}, (_,i) => i+1);
    const sharpScore = cliqueScore(points, sharpWeights);
    const sharpTwiceBound = points.length * (n*(n+1)/2+n);
    if (2*sharpScore !== sharpTwiceBound) throw new Error("weighted attainment failed");
    rows.push({n, mode:rank <= 3 ? "exhaustive" : "seeded", orders:orders.length,
      weightedChecks:2*orders.length, maxUniform, sharpScore});
  }
  return {seed:"0x7c00325e", rows};
}

if (typeof module !== "undefined") module.exports = {verifyAffineOrders};
if (typeof require !== "undefined" && require.main === module) {
  process.stdout.write(JSON.stringify(verifyAffineOrders(), null, 2) + "\n");
}
