// Independent of the covering search. All six-vertex families fit in 20 bits.
// A seventh vertex contributes its link graph on the six existing vertices.
function combinations(n, k) {
  const answer = [];
  function visit(values, start) {
    if (values.length === k) { answer.push(values.slice()); return; }
    for (let i = start; i + k - values.length <= n; i++) {
      values.push(i);
      visit(values, i + 1);
      values.pop();
    }
  }
  visit([], 0);
  return answer;
}

function sixVertexExtensionCheck() {
  const pairs = combinations(6, 2);
  const triples = combinations(6, 3);
  const quads = combinations(6, 4);
  const full = (1 << triples.length) - 1;
  function maskOn(collection, vertices) {
    return collection.reduce((mask, edge, i) =>
      edge.every(v => vertices.includes(v)) ? mask | 1 << i : mask, 0);
  }
  const forbidden = quads.map(q => maskOn(triples, q));
  const triangle = triples.map(e => maskOn(pairs, e));
  const popcount = new Uint8Array(full + 1);
  for (let i = 1; i <= full; i++) popcount[i] = popcount[i >>> 1] + (i & 1);
  let maximum = 0;
  let maximumFamilies = [];
  for (let h = 0; h <= full; h++) {
    if (popcount[h] < maximum || forbidden.some(q => (h & q) === q)) continue;
    if (popcount[h] > maximum) { maximum = popcount[h]; maximumFamilies = []; }
    maximumFamilies.push(h);
  }
  if (maximum !== 14) throw Error("Unexpected six-vertex maximum.");
  const lookup = new Map(triples.map((e, i) => [e.join(","), i]));
  const permutations = [];
  function permute(p, remaining) {
    if (remaining.length === 0) {
      permutations.push(triples.map(e => lookup.get(e.map(v => p[v]).sort((a,b) => a-b).join(","))));
      return;
    }
    for (const x of remaining) permute(p.concat(x), remaining.filter(y => x !== y));
  }
  permute([], [0, 1, 2, 3, 4, 5]);
  const unseen = new Set(maximumFamilies);
  const orbits = [];
  for (const h of maximumFamilies) {
    if (!unseen.has(h)) continue;
    const orbit = new Set();
    for (const permutation of permutations) {
      let mapped = 0;
      for (let i = 0; i < triples.length; i++) {
        if (h & 1 << i) mapped |= 1 << permutation[i];
      }
      orbit.add(mapped);
    }
    for (const image of orbit) {
      if (!unseen.delete(image)) throw Error("Orbits overlapped or had an invalid family.");
    }
    const present = triangle.filter((_, i) => h & 1 << i);
    let maxLink = 0;
    let admissibleTens = 0;
    for (let l = 0; l < 1 << pairs.length; l++) {
      if (present.some(t => (l & t) === t)) continue;
      maxLink = Math.max(maxLink, popcount[l]);
      if (popcount[l] >= 10) admissibleTens++;
    }
    orbits.push({edge_mask: h, orbit_size: orbit.size, max_link: maxLink,
      links_with_at_least_ten_edges: admissibleTens});
  }
  if (unseen.size || orbits.some(o => o.max_link >= 10)) throw Error("Incomplete upper bound.");
  // With at least 24 edges, a seven-vertex family has a six-vertex deletion
  // with at least ceil(4*24/7)=14 edges. Its link would then have at least 10.
  return {six_vertex_families: full + 1, six_vertex_maximum: maximum,
    maximizing_families: maximumFamilies.length, permutations: permutations.length, orbits,
    seven_vertex_upper: 23};
}

if (typeof module !== "undefined" && typeof require !== "undefined") {
  module.exports = {sixVertexExtensionCheck};
  if (require.main === module) console.log(JSON.stringify(sixVertexExtensionCheck(), null, 2));
}
