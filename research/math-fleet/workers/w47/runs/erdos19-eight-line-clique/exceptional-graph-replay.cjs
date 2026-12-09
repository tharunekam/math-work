"use strict";

// Vertices 0, 1, 2 are the three hubs. Vertices 3 through 7 induce a five-cycle.
const numberOfLines = 8;
const maximumLoss = 23;
const edges = [];
for (let right = 0; right < numberOfLines; right++) {
  for (let left = 0; left < right; left++) {
    const gap = right - left;
    if (left < 3 || gap === 1 || gap === 4) edges.push([left,right]);
  }
}

function population(mask) {
  let count = 0;
  for (; mask; mask &= mask - 1) count++;
  return count;
}

function pairLoss(size) {
  return size * (size - 1) / 2 - 1;
}

// Each nonsingleton point represents a clique. Its edges must be covered
// exactly once by all points. Single-line points are introduced at the leaves.
const pointOptions = [];
const optionsAtEdge = edges.map(() => []);
for (let lines = 1; lines < (1 << numberOfLines); lines++) {
  const size = population(lines);
  if (size < 2) continue;
  let covered = 0;
  for (let i = 0; i < edges.length; i++) {
    const [left,right] = edges[i];
    if ((lines >> left & 1) && (lines >> right & 1)) covered |= 1 << i;
  }
  if (population(covered) !== size * (size - 1) / 2) continue;
  const option = {lines,covered};
  pointOptions.push(option);
  for (let i = 0; i < edges.length; i++) {
    if (covered >> i & 1) optionsAtEdge[i].push(option);
  }
}

const states = {
  nodes:0, leaves:0, degree_over5:0, impossible_minimum_support:0,
  cost_over23:0, within_size_and_loss:0, exact13_and_cost:0,
};
const minimumHist = {};
const feasibleSupport = {};
const lineSizes = Array(numberOfLines).fill(0);

function placeSingleLinePoints(base, index, support, loss) {
  if (index === numberOfLines) {
    feasibleSupport[support] = (feasibleSupport[support] || 0) + 1;
    if (support === 13) states.exact13_and_cost++;
    return;
  }
  for (let size = base[index]; size <= 5; size++) {
    const revised = loss + pairLoss(size) - pairLoss(base[index]);
    if (revised <= maximumLoss)
      placeSingleLinePoints(base,index + 1,support + size - base[index],revised);
  }
}

function inspectPartition(points) {
  states.leaves++;
  const base = lineSizes.map(size => Math.max(3,size));
  const minSupport = points + base.reduce((sum,size,i) => sum + size - lineSizes[i],0);
  const loss = base.reduce((sum,size) => sum + pairLoss(size),0);
  const key = minSupport + "," + loss;
  minimumHist[key] = (minimumHist[key] || 0) + 1;
  if (minSupport > 13) {
    states.impossible_minimum_support++;
    return;
  }
  if (loss > maximumLoss) {
    states.cost_over23++;
    return;
  }
  states.within_size_and_loss++;
  placeSingleLinePoints(base,0,minSupport,loss);
}

function search(uncovered, points) {
  states.nodes++;
  if (uncovered === 0) {
    inspectPartition(points);
    return;
  }
  let smallest;
  for (let todo = uncovered; todo; todo &= todo - 1) {
    const position = 31 - Math.clz32(todo & -todo);
    const options = optionsAtEdge[position].filter(
      option => (option.covered & uncovered) === option.covered);
    if (!smallest || options.length < smallest.length) smallest = options;
  }
  for (const option of smallest) {
    const incident = [];
    for (let i = 0; i < numberOfLines; i++) {
      if (option.lines >> i & 1) incident.push(i);
    }
    for (const i of incident) lineSizes[i]++;
    if (incident.every(i => lineSizes[i] <= 5))
      search(uncovered ^ option.covered,points + 1);
    else
      states.degree_over5++;
    for (const i of incident) lineSizes[i]--;
  }
}

search((1 << edges.length) - 1,0);
console.log(JSON.stringify({
  vertices:numberOfLines, edges:edges.length, allowed_point_cliques:pointOptions.length,
  states, hist:minimumHist, feasible_support:feasibleSupport,
},null,2));
