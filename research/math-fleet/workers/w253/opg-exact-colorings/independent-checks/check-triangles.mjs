// Independent replay of the cyclic triangle colors and induced palettes.
// Run with Node.js: node check-triangles.mjs
function countBits(mask) {
  let count = 0;
  while (mask !== 0) {
    mask &= mask - 1;
    count++;
  }
  return count;
}

function coloredEdges(length) {
  const edges = new Map();
  const put = (first, second, direction) => {
    const key = Math.min(first, second) + "," + Math.max(first, second);
    if (edges.has(key)) throw new Error("Two directions use the same edge");
    edges.set(key, [first, second, direction]);
  };
  for (let direction = 0; direction < length; direction++) {
    for (let start = 0; start < length; start++) {
      const a = start;
      const b = length + (start + direction) % length;
      const c = 2 * length + (start + 2 * direction) % length;
      put(a, b, direction);
      put(a, c, direction);
      put(b, c, direction);
    }
  }
  if (edges.size !== 3 * length * length) throw new Error("Incomplete three-layer design");
  return Array.from(edges.values());
}

function selected(mask, vertex) {
  return Boolean((mask >> vertex) & 1);
}

function checkRightSubsets(length, extras, edges) {
  const size = 3 * length + extras;
  const markers = new Uint32Array(2 ** size);
  const all = (1 << length) - 1;
  let aboveThreshold = 0;
  let largestMissing = 0;
  for (let mask = 0; mask < markers.length; mask++) {
    let seen = 0;
    for (const [a, b, direction] of edges) {
      if (selected(mask, a) && selected(mask, b)) seen |= 1 << direction;
    }
    markers[mask] = seen;
    const count = countBits(mask);
    if (count > length + extras) {
      aboveThreshold++;
      if (seen !== all) throw new Error("Large right-hand set missed a marker");
    }
    if (seen !== all) largestMissing = Math.max(largestMissing, count);
  }
  if (largestMissing !== length + extras) throw new Error("Unattained marker threshold");
  return {markers, aboveThreshold, largestMissing};
}

function checkWholeGraph(length, extras, p, d, edges, markers) {
  const size = 3 * length + extras;
  const c = p * size + d + 1;
  const colored = [];
  for (let i = 0; i < p; i++) {
    for (let j = 0; j < size; j++) colored.push([size + i, j, 1 + i * size + j]);
  }
  for (const [a, b, direction] of edges) {
    if (direction < d) colored.push([a, b, 1 + p * size + direction]);
  }
  const spectrum = new Set();
  const subsets = 2 ** (size + p);
  for (let mask = 0; mask < subsets; mask++) {
    const palette = new Set([0]);
    for (const [a, b, color] of colored) {
      if (selected(mask, a) && selected(mask, b)) palette.add(color);
    }
    const right = mask & (markers.length - 1);
    const expected = 1 + countBits(mask >> size) * countBits(right) +
      countBits(markers[right] & ((1 << d) - 1));
    if (palette.size !== expected) throw new Error("Induced palette count disagrees");
    spectrum.add(palette.size);
  }
  if (!spectrum.has(c)) throw new Error("The full coloring misses a color");
  const exclusions = [];
  for (let m = 2; m < c; m++) {
    if (m <= size + d + 1 || m <= p * (length + extras) + d + 1) continue;
    let hasSmallDivisor = false;
    for (let i = 2; i <= p; i++) {
      if ((m - 1 - d) % i === 0) hasSmallDivisor = true;
    }
    if (hasSmallDivisor) continue;
    if (spectrum.has(m)) throw new Error("Arithmetic exclusion disagrees with actual edges");
    exclusions.push(m);
  }
  return {subsets, p, L: length, e: extras, d, c, arithmetic_exclusions: exclusions};
}

function main() {
  let edgeCount = 0;
  let rightCount = 0;
  let wholeCount = 0;
  const thresholdChecks = [];
  const graphs = [];
  for (let length = 1; length <= 151; length += 2) edgeCount += coloredEdges(length).length;
  for (const length of [1, 3, 5]) {
    const edges = coloredEdges(length);
    for (let extras = 0; extras <= 2; extras++) {
      const {markers, aboveThreshold, largestMissing} = checkRightSubsets(length, extras, edges);
      rightCount += markers.length;
      thresholdChecks.push({L: length, e: extras, subsets: markers.length,
        above_threshold: aboveThreshold, largest_set_missing_a_marker: largestMissing});
      if (length > 3) continue;
      for (let p = 2; p <= 4; p++) {
        for (let d = 0; d <= length; d++) {
          const {subsets, ...graph} = checkWholeGraph(length, extras, p, d, edges, markers);
          wholeCount += subsets;
          graphs.push(graph);
        }
      }
    }
  }
  return {
    odd_sizes: [1, 151], cyclic_graphs: 76, unique_colored_edges_checked: edgeCount,
    subset_count: rightCount, full_coloring_subset_count: wholeCount,
    large_subset_checks: thresholdChecks, full_coloring_instances: graphs.length,
    certified_arithmetic_exclusions: graphs.reduce((n, g) => n + g.arithmetic_exclusions.length, 0),
    examples: graphs.filter(g => g.arithmetic_exclusions.length > 0).slice(-7)
  };
}

console.log(JSON.stringify(main(), null, 2));
