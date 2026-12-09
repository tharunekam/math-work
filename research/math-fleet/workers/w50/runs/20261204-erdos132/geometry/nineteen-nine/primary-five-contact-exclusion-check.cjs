'use strict';
const {graphOrbits, coverAtMost} = require('./diameter-blocks.cjs');
const {primaryFiveContactEquality} = require('./primary-five-contact-equality.cjs');
const {largestInducedMatching} = require('./induced-diameter-gaps.cjs');

function matchingWitnesses() {
  const graphs = graphOrbits(12, 9, 11);
  const rows = [];
  for (let index = 0; index < graphs.length; index++) {
    const edges = graphs[index];
    if (coverAtMost(edges, 5)) continue;
    if (!primaryFiveContactEquality(12, edges).active) continue;
    const matching = largestInducedMatching(edges).slice(0, 3);
    const vertices = new Set(matching.flat());
    if (matching.length !== 3 || vertices.size !== 6) throw Error('missing induced triple');
    const induced = edges.filter(([a, b]) => vertices.has(a) && vertices.has(b));
    if (induced.length !== 3 || induced.some(edge =>
        !matching.some(pair => pair[0] === edge[0] && pair[1] === edge[1]))) {
      throw Error('extra diameter within matching endpoints');
    }
    rows.push({i: index, diameterEdges: edges,
      matchingEdgeIndices: matching.map(pair =>
        edges.findIndex(edge => pair[0] === edge[0] && pair[1] === edge[1])),
      matchingEdges: matching, inducedVertices: [...vertices].sort((a, b) => a - b)});
  }
  if (rows.length !== 10) throw Error('incorrect H5 tree universe');
  return rows;
}

function varianceChecks() {
  const circle = [[5,0],[-5,0],[0,5],[0,-5]];
  for (const a of [-1,1]) for (const b of [-1,1]) {
    circle.push([3*a,4*b], [4*a,3*b]);
  }
  const grid = [];
  for (let x = -2; x <= 2; x++) for (let y = -2; y <= 2; y++) {
    grid.push([BigInt(x),BigInt(y)]);
  }
  const dot = (a,b) => a[0]*b[0]+a[1]*b[1];
  const det = (a,b) => a[0]*b[1]-a[1]*b[0];
  const distance = (a,b) => (a[0]-b[0])**2n+(a[1]-b[1])**2n;
  let triples = 0, fixtures = 0;
  for (let i = 0; i < circle.length; i++) {
    for (let j = i+1; j < circle.length; j++) {
      for (let k = j+1; k < circle.length; k++) {
        const W = [circle[i],circle[j],circle[k]].map(p => p.map(BigInt));
        if ([dot(W[0],W[1]),dot(W[0],W[2]),dot(W[1],W[2])].some(v => v >= 0n)) continue;
        let weights = [det(W[1],W[2]),det(W[2],W[0]),det(W[0],W[1])];
        if (weights[0] < 0n) weights = weights.map(v => -v);
        if (weights.some(v => v <= 0n)) throw Error('nonpositive surrounding weights');
        const mass = weights.reduce((a,b) => a+b,0n);
        for (let axis = 0; axis < 2; axis++) {
          if (weights.reduce((sum,a,index) => sum+a*W[index][axis],0n) !== 0n) {
            throw Error('barycentric coordinate identity');
          }
        }
        triples++;
        for (const A of grid) for (const B of grid) for (const C of grid) {
          const mates = [A,B,C];
          const sum = [0n,1n].map(axis => weights.reduce(
            (value,a,index) => value+a*mates[index][Number(axis)],0n));
          const squareSum = weights.reduce((value,a,index) => value+a*dot(mates[index],mates[index]),0n);
          const variance = mass*squareSum-dot(sum,sum);
          const pairDistances = [distance(A,B),distance(A,C),distance(B,C)];
          const pairVariance = weights[0]*weights[1]*pairDistances[0] +
            weights[0]*weights[2]*pairDistances[1]+weights[1]*weights[2]*pairDistances[2];
          if (variance !== pairVariance) throw Error('weighted variance identity');
          const diameter = pairDistances.reduce((a,b) => a > b ? a : b,0n);
          if (3n*variance > diameter*mass*mass) throw Error('three-mate variance bound');
          const covariance = weights.reduce((value,a,index) => value+a*dot(mates[index],W[index]),0n);
          if (covariance*covariance > 25n*variance) throw Error('centered weighted Cauchy bound');
          fixtures++;
        }
      }
    }
  }
  return {rationalCircleDirections: circle.length, surroundingTriples: triples,
    integerMateTriples: fixtures, failures: 0};
}

function disconnectedBounds() {
  const rows = [];
  function visit(remaining,minimum,parts) {
    if (!remaining) {
      if (parts.length < 2) return;
      const edges = parts.reduce((sum,size) => sum+(size < 2 ? 0 : 2*size-3),0);
      if (edges > 9) throw Error('disconnected seven-site outerplanar bound');
      rows.push({components: parts.slice(),edgeBound: edges});
      return;
    }
    for (let size = minimum; size <= remaining; size++) {
      parts.push(size);
      visit(remaining-size,size,parts);
      parts.pop();
    }
  }
  visit(7,1,[]);
  return {partitions: rows, maximumEdges: Math.max(...rows.map(row => row.edgeBound))};
}

function run() {
  return {matchingWitnesses: matchingWitnesses(), variance: varianceChecks(),
    disconnected: disconnectedBounds(),
    rationalBounds: {diameterUpper: [9,8], minimumUpper: [7,48],
      twiceDiameterMinimumUpper: [21,64], sixMinimumUpper: [7,8]}};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
