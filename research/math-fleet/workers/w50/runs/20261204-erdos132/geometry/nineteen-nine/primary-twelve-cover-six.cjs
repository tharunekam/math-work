'use strict';
const {graphOrbits, coverAtMost} = require('./diameter-blocks.cjs');

function coverWitness(edges, budget) {
  if (!edges.length) return [];
  if (!budget) return null;
  for (const vertex of edges[0]) {
    const rest = coverWitness(edges.filter(edge => !edge.includes(vertex)), budget - 1);
    if (rest !== null) return [vertex, ...rest].sort((a, b) => a - b);
  }
  return null;
}

function run() {
  const graphs = graphOrbits(12, 9, 11);
  if (graphs.length !== 786) throw Error('unexpected twelve-endpoint universe');
  const removed = [];
  const retained = [];
  for (let index = 0; index < graphs.length; index++) {
    const edges = graphs[index];
    const parent = Array.from({length: 12}, (_, vertex) => vertex);
    const root = vertex => {
      while (parent[vertex] !== vertex) vertex = parent[vertex];
      return vertex;
    };
    for (const [a, b] of edges) {
      const left = root(a), right = root(b);
      if (left === right) throw Error('diameter orbit is not a forest');
      parent[left] = right;
    }
    const cover = coverWitness(edges, 5);
    if (Boolean(cover) !== coverAtMost(edges, 5)) {
      throw Error('cover certificate disagrees with existing classifier');
    }
    if (cover) {
      removed.push({i: index, cover});
      continue;
    }
    const matching = Array.from({length: 6}, (_, vertex) => [vertex, vertex + 6]);
    if (!matching.every(([a, b]) => edges.some(([u, v]) => u === a && v === b))) {
      throw Error('cover-six orbit lacks the opposite perfect matching');
    }
    const upperCover = coverWitness(edges, 6);
    if (!upperCover || upperCover.length !== 6) throw Error('incorrect exact cover');
    retained.push({i: index, diameterEdges: edges.length, cover: upperCover, matching});
  }
  if (removed.length !== 746 || retained.length !== 40 ||
      retained.some((row, index) => row.i !== 746 + index)) {
    throw Error('unexpected cover-six partition');
  }
  return {points: 12, rankCount: 9, diameterEdgeCap: 11, enumerated: graphs.length,
    allForests: true, removed, retained};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
