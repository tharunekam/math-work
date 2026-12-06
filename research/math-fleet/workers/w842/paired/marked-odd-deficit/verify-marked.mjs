// Run with node verify-marked.mjs. The implementation uses only integer masks.
// Zero is reserved for the designated effective color. Marks start at one.

function edgesOn(n) {
  const edges = [];
  for (let j = 1; j < n; ++j)
    for (let i = 0; i < j; ++i) edges.push([i, j]);
  return edges;
}

function parity(mask) {
  let result = 0;
  while (mask) {
    mask &= mask - 1;
    result ^= 1;
  }
  return result;
}

function canonicalMarks(n, pairs) {
  return Array.from({length: n}, (_, i) =>
    1 + (i < 2 * pairs ? Math.floor(i / 2) : i - pairs));
}

// An exact palette-parity search. In designated mode every edge of color zero
// is already recorded in fixedZero. The other initially fixed edges are forced
// by identical marks. In free mode no edge uses the reserved color zero.
function complete(marks, fixedZero, fullOdd, colorLimit) {
  const n = marks.length;
  const edges = edgesOn(n);
  const color = new Int8Array(edges.length).fill(-1);
  for (const [e, [i, j]] of edges.entries()) {
    if (fixedZero !== null && (fixedZero >> e & 1)) color[e] = 0;
    if (marks[i] === marks[j]) {
      if (color[e] === 0) return {nodes: 0, witness: null};
      color[e] = marks[i];
    }
  }

  const tests = edges.map(() => []);
  const full = (1 << n) - 1;
  for (let set = 1; set <= full; ++set) {
    let vertices = 0, fixedColors = 0;
    for (let v = 0; v < n; ++v) {
      if (!(set >> v & 1)) continue;
      vertices++;
      fixedColors |= 1 << marks[v];
    }
    if (vertices < 3) continue;
    const odd = (vertices * (vertices + 1) / 2 + (set === full && fullOdd ? 1 : 0)) % 2;
    const unknown = [];
    for (const [e, [i, j]] of edges.entries()) {
      if (!(set >> i & 1) || !(set >> j & 1)) continue;
      if (color[e] < 0) unknown.push(e);
      else fixedColors |= 1 << color[e];
    }
    if (unknown.length) tests[unknown.at(-1)].push({unknown, fixedColors, odd});
    else if (parity(fixedColors) !== odd) return {nodes: 0, witness: null};
  }

  const open = edges.map((_, i) => i).filter(i => color[i] < 0);
  const lastLabel = colorLimit - (fixedZero === null ? 0 : 1);
  let nodes = 0;
  function assign(position, nextFresh) {
    nodes++;
    if (position === open.length) return Array.from(color);
    const e = open[position], [i, j] = edges[e];
    for (let z = 1; z <= Math.min(nextFresh, lastLabel); ++z) {
      if (z === marks[i] || z === marks[j]) continue;
      color[e] = z;
      const valid = tests[e].every(({unknown, fixedColors, odd}) => {
        let present = fixedColors;
        for (const index of unknown) present |= 1 << color[index];
        return parity(present) === odd;
      });
      if (valid) {
        const result = assign(position + 1, Math.max(nextFresh, z + 1));
        if (result) return result;
      }
    }
    color[e] = -1;
    return null;
  }
  const witness = assign(0, 1 + Math.max(...marks));
  return {nodes, witness};
}

function permutations(n) {
  const out = [];
  function visit(order, used) {
    if (order.length === n) {
      out.push(order);
      return;
    }
    for (let v = 0; v < n; ++v)
      if (!(used >> v & 1)) visit([...order, v], used | 1 << v);
  }
  visit([], 0);
  return out;
}

// The designated color is used as an anchor edge, but no anchor in this
// restriction has it as its mark. Enumerate all nonisolated graph supports,
// then identify vertex permutations preserving the mark equivalence relation.
function designatedCatalog(n) {
  const edges = edgesOn(n), orders = permutations(n), results = [];
  const number = Array.from({length: n}, () => Array(n));
  for (const [e, [i, j]] of edges.entries()) number[i][j] = number[j][i] = e;
  for (let pairs = 0; pairs <= Math.floor(n / 2); ++pairs) {
    const marks = canonicalMarks(n, pairs);
    const images = orders
      .filter(p => edges.every(([i,j]) =>
        (marks[i] === marks[j]) === (marks[p[i]] === marks[p[j]])))
      .map(p => edges.map(([i, j]) => number[p[i]][p[j]]));
    const seen = new Uint8Array(1 << edges.length);
    let classes = 0, labeled = 0, nodes = 0;
    const witnesses = [];
    for (let mask = 0; mask < seen.length; ++mask) {
      const chosen = [];
      let vertices = 0, good = true;
      for (const [e, [i,j]] of edges.entries()) {
        if (!(mask >> e & 1)) continue;
        if (marks[i] === marks[j]) { good = false; break; }
        chosen.push(e);
        vertices |= (1 << i) | (1 << j);
      }
      if (!good || vertices !== (1 << n) - 1) continue;
      labeled++;
      if (seen[mask]) continue;
      classes++;
      for (const image of images) {
        let translated = 0;
        for (const e of chosen) translated |= 1 << image[e];
        seen[translated] = 1;
      }
      const result = complete(marks, mask, false, n * (n + 1) / 2);
      nodes += result.nodes;
      if (result.witness)
        witnesses.push({mask, support: chosen.map(e => edges[e]), edgeColors: result.witness});
    }
    results.push({pairs, labeled, classes, nodes, witnesses});
  }
  return results;
}

function check(condition, message) {
  if (!condition) throw new Error(message);
}

function sharpExample() {
  const point = [[0,0],[1,0],[2,0],[0,1],[1,1],[2,1]];
  const slopes = [[1,0],[0,1],[1,1],[1,2]];
  function direction(i,j) {
    const dx = point[i][0] - point[j][0], dy = point[i][1] - point[j][1];
    return slopes.findIndex(([a,b]) => (a * dy - b * dx) % 3 === 0);
  }
  const deficits = [];
  for (let mask = 0; mask < 64; ++mask) {
    const colors = new Set();
    let size = 0;
    for (let i = 0; i < 6; ++i) {
      if (!(mask >> i & 1)) continue;
      size++;
      colors.add(4 + i);  // distinct private marks
      for (let j = 0; j < i; ++j)
        if (mask >> j & 1) colors.add(direction(i,j));
    }
    const loss = size * (size + 1) / 2 - colors.size;
    check(mask === 63 ? loss === 11 : loss % 2 === 0, "sharp example");
    deficits.push(loss);
  }
  return [...new Set(deficits)].sort((a,b) => a-b);
}

function verify() {
  const five = designatedCatalog(5), six = designatedCatalog(6);
  const candidates = five.flatMap(row => row.witnesses);
  check(candidates.length === 1 && candidates[0].mask === 116,
    "only K3 plus K2 can cover five unrestricted anchors");
  check(six.every(row => !row.witnesses.length),
    "six nonisolated effective vertices cannot have every restriction even");
  const highSix = [];
  for (let pairs = 0; pairs <= 3; ++pairs) {
    const result = complete(canonicalMarks(6, pairs), null, true, 8);
    check(result.witness === null, "six anchors with full odd deficit at least thirteen");
    highSix.push({pairs, nodes: result.nodes});
  }
  return {five, six, highSix, sharpLosses: sharpExample()};
}
console.log(JSON.stringify(verify(), null, 2));
