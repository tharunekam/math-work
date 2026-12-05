"use strict";

function factorial(n) {
  let result = 1n;
  for (let i = 2; i <= n; i++) result *= BigInt(i);
  return result;
}

function cube(n) {
  const vertices = 2 ** n;
  const edgeIndex = Array.from({ length: vertices }, () => Array(n));
  const squares = [];
  let edgeCount = 0;
  for (let axis = 0; axis < n; axis++) {
    for (let x = 0; x < vertices; x++) {
      if (x & (1 << axis)) continue;
      edgeIndex[x][axis] = edgeIndex[x ^ (1 << axis)][axis] = edgeCount++;
    }
  }
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      for (let x = 0; x < vertices; x++) {
        if (x & ((1 << i) | (1 << j))) continue;
        squares.push([edgeIndex[x][i], edgeIndex[x][j],
          edgeIndex[x ^ (1 << j)][i], edgeIndex[x ^ (1 << i)][j]]);
      }
    }
  }
  return { n, vertices, edgeIndex, edgeCount, squares };
}

function pathsFrom(graph, hasEdge, origin) {
  const count = Array(graph.vertices).fill(0);
  count[0] = 1;
  for (let used = 0; used < graph.vertices; used++) {
    for (let i = 0; i < graph.n; i++) {
      if (!(used & (1 << i)) && hasEdge(graph.edgeIndex[origin ^ used][i])) {
        count[used | (1 << i)] += count[used];
      }
    }
  }
  return count;
}

function partitions(n) {
  const result = [];
  function extend(labels, largest) {
    if (labels.length === n) {
      result.push(labels);
      return;
    }
    for (let label = 0; label <= largest + 1; label++) {
      extend([...labels, label], Math.max(largest, label));
    }
  }
  extend([], -1);
  return result;
}

function shadowDegree(graph, hasEdge, origin, labels) {
  const classes = 1 + Math.max(...labels);
  const sizes = Array(classes).fill(0);
  const stride = Array(classes).fill(1);
  for (const label of labels) sizes[label]++;
  for (let i = 1; i < classes; i++) stride[i] = stride[i - 1] * (sizes[i - 1] + 1);
  const boxSize = stride[classes - 1] * (1 + sizes[classes - 1]);
  const incident = Array.from({ length: boxSize }, () => new Set());
  for (let bits = 0; bits < graph.vertices; bits++) {
    let state = 0;
    for (let i = 0; i < graph.n; i++) if (bits & (1 << i)) state += stride[labels[i]];
    for (let i = 0; i < graph.n; i++) {
      if ((bits & (1 << i)) || !hasEdge(graph.edgeIndex[origin ^ bits][i])) continue;
      const label = labels[i];
      incident[state].add(label + 1);
      incident[state + stride[label]].add(-label - 1);
    }
  }
  const maximum = Math.max(...incident.map(neighbors =>
    [...neighbors].reduce((degree, code) => degree + sizes[Math.abs(code) - 1], 0)));
  return { sizes, maximum };
}

const output = { middle_cases: 0, min_slack: Infinity, cubes: [] };
const chooseTwo = z => z * (z - 1) / 2;
for (let x = 0; x <= 4; x++) {
  for (let y = 0; y <= 4; y++) {
    const coverage = 4 * x + 4 * y - x * y;
    const failures = 6 * chooseTwo(x) + 6 * chooseTwo(y) - chooseTwo(x) * chooseTwo(y);
    const slack = failures - 2 * (coverage - 7);
    if (slack < 0) throw Error("middle-square inequality");
    output.middle_cases++;
    output.min_slack = Math.min(output.min_slack, slack);
  }
}
output.eight_upper = Number(factorial(8) / 16n * 17n / 18n);

for (let n = 1; n <= 3; n++) {
  const graph = cube(n);
  const labelsList = partitions(n);
  const row = { n, graphs: 0, max_fixed_antipodes: 0, max_ordered_sum: 0, shadow_checks: 0,
    finite_density_checks: 0 };
  const ranks = Array.from({ length: graph.vertices }, (_, i) =>
    i.toString(2).split("1").length - 1);
  for (let mask = 0; mask < 2 ** graph.edgeCount; mask++) {
    const hasEdge = e => Boolean(mask & (1 << e));
    if (graph.squares.some(square => square.every(hasEdge))) continue;
    const counts = Array.from({ length: graph.vertices }, (_, x) => pathsFrom(graph, hasEdge, x));
    const antipodal = counts.map(c => c[graph.vertices - 1]);
    row.graphs++;
    row.max_fixed_antipodes = Math.max(row.max_fixed_antipodes, ...antipodal);
    row.max_ordered_sum = Math.max(row.max_ordered_sum, antipodal.reduce((a, b) => a + b, 0));
    const edges = BigInt(mask.toString(2).split("1").length - 1);
    const N = BigInt(graph.vertices);
    for (let k = 1; k <= n; k++) {
      let geodesics = 0n;
      for (const from of counts) for (let s = 0; s < from.length; s++) {
        if (ranks[s] === k) geodesics += BigInt(from[s]);
      }
      const allRepeated = N * (BigInt(n) ** BigInt(k) - factorial(n) / factorial(n - k));
      if ((geodesics + allRepeated) * N ** BigInt(k - 1) < (2n * edges) ** BigInt(k))
        throw Error("finite density bound");
      row.finite_density_checks++;
    }
    for (const labels of labelsList) {
      for (let x = 0; x < graph.vertices; x++) {
        const { maximum, sizes } = shadowDegree(graph, hasEdge, x, labels);
        const labelWeight = sizes.reduce((p, v) => p * BigInt(v) ** BigInt(v), 1n);
        const permutations = sizes.reduce((p, v) => p * factorial(v), 1n);
        if ((1n << BigInt(n - 1)) * BigInt(antipodal[x]) * labelWeight >
            BigInt(maximum) ** BigInt(n) * permutations) throw Error("shadow transfer");
        row.shadow_checks++;
      }
    }
  }
  output.cubes.push(row);
}
console.log(JSON.stringify(output, null, 2));
