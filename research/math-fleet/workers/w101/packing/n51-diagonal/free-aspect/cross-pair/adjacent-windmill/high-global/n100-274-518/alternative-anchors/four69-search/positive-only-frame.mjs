export function positiveFrame(poses, side, options = {}) {
  const n = poses.length;
  const lower = 4 * n;
  const upper = lower + 1;
  const count = upper + 1;
  const parent = Array.from({ length: count }, (_, i) => i);
  function find(node) {
    while (parent[node] !== node) {
      parent[node] = parent[parent[node]];
      node = parent[node];
    }
    return node;
  }
  function join(a, b) {
    a = find(a); b = find(b);
    if (a !== b) parent[b] = a;
  }
  const boxes = poses.map(([x, y, w, h]) => [x, x + w, y, y + h]);
  for (let i = 0; i < n; i++) {
    for (let face = 0; face < 4; face++) {
      if (boxes[i][face] === (face % 2 ? side : 0) && options.keepWalls !== false) {
        join(4 * i + face, face % 2 ? upper : lower);
      }
    }
  }
  const separators = [];
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) {
      const choices = [];
      for (let axis = 0; axis < 2; axis++) {
        const offset = 2 * axis;
        const cross = 2 - offset;
        const overlap = Math.min(boxes[a][cross + 1], boxes[b][cross + 1]) -
          Math.max(boxes[a][cross], boxes[b][cross]);
        for (const [before, after] of [[a, b], [b, a]]) {
          const slack = boxes[after][offset] - boxes[before][offset + 1];
          if (slack < 0) continue;
          choices.push({ before, after, axis, slack });
          if (options.keepContacts !== false && slack === 0 && overlap > 0) {
            join(4 * before + offset + 1, 4 * after + offset);
          }
        }
      }
      if (!choices.length) throw new Error("provisional positive rectangles overlap");
      choices.sort((a, b) => (options.preferSmallSlack ? a.slack - b.slack : b.slack - a.slack) ||
        a.axis - b.axis || a.before - b.before);
      separators.push(choices[0]);
    }
  }
  const groups = new Map();
  function group(node) {
    const key = find(node);
    if (!groups.has(key)) groups.set(key, groups.size);
    return groups.get(key);
  }
  const rectangles = boxes.map((_, i) => [0, 1, 2, 3].map(face => group(4 * i + face)));
  const lo = group(lower), hi = group(upper);
  const edges = [[lo, hi, 1]];
  for (let node = 0; node < groups.size; node++) edges.push([lo, node, 0], [node, hi, 0]);
  for (const [x, right, y, top] of rectangles) edges.push([x, right, 1], [y, top, 1]);
  const neighbors = rectangles.map(() => [[], [], [], []]);
  for (const { before, after, axis } of separators) {
    const offset = 2 * axis;
    edges.push([rectangles[before][offset + 1], rectangles[after][offset], 0]);
    neighbors[before][offset + 1].push(after);
    neighbors[after][offset].push(before);
  }
  const sourceCoordinates = Array(groups.size).fill(null);
  for (let i = 0; i < n; i++) for (let face = 0; face < 4; face++) {
    const group = rectangles[i][face];
    const value = boxes[i][face];
    if (sourceCoordinates[group] !== null && sourceCoordinates[group] !== value) throw new Error("inconsistent source coordinate");
    sourceCoordinates[group] = value;
  }
  sourceCoordinates[lo] = 0;
  sourceCoordinates[hi] = side;
  return { count: groups.size, edges, lower: lo, upper: hi, rectangles, gaps: [], separators, neighbors, sourceCoordinates };
}

export function forceBoundaryContacts(model, equalities = []) {
  const count = model.count;
  const bits = Array.from({ length: count }, (_, i) => 1n << BigInt(i));
  const reach = bits.slice(), strict = Array(count).fill(0n);
  const edges = [...model.edges];
  for (const [first, second] of equalities) edges.push([first, second, 0], [second, first, 0]);
  for (const [from, to, positive] of edges) {
    reach[from] |= bits[to];
    if (positive) strict[from] |= bits[to];
  }
  for (let via = 0; via < count; via++) {
    for (let from = 0; from < count; from++) {
      if (!(reach[from] & bits[via])) continue;
      if (strict[from] & bits[via]) strict[from] |= reach[via];
      strict[from] |= strict[via];
      reach[from] |= reach[via];
    }
  }
  if (strict.some((row, node) => row & bits[node])) return { status: "strict_order_cycle" };
  const forced = [];
  function compatible(first, second) {
    return !(strict[first] & bits[second]) && !(strict[second] & bits[first]);
  }
  function same(first, second) {
    return Boolean((reach[first] & bits[second]) && (reach[second] & bits[first]));
  }
  function imposeBefore(first, second) {
    if (reach[first] & bits[second]) return;
    const next = reach[second], positive = strict[second];
    for (let node = 0; node < count; node++) {
      if (!(reach[node] & bits[first])) continue;
      if (strict[node] & bits[first]) strict[node] |= next;
      strict[node] |= positive;
      reach[node] |= next;
    }
  }
  while (true) {
    let choice = null, split = null;
    for (let tile = 0; tile < model.rectangles.length && !choice; tile++) {
      const box = model.rectangles[tile];
      for (let face = 0; face < 4; face++) {
        const origin = box[face];
        const wall = face % 2 ? model.upper : model.lower;
        if (same(origin, wall)) continue;
        const candidates = [];
        if (compatible(origin, wall)) candidates.push(wall);
        const cross = face < 2 ? 2 : 0;
        let already = false;
        for (const other of model.neighbors[tile][face]) {
          const neighbor = model.rectangles[other];
          if ((reach[box[cross + 1]] & bits[neighbor[cross]]) ||
              (reach[neighbor[cross + 1]] & bits[box[cross]])) continue;
          const opposite = neighbor[face ^ 1];
          if (same(origin, opposite)) { already = true; break; }
          if (compatible(origin, opposite) && !candidates.some(node => same(node, opposite))) {
            candidates.push(opposite);
          }
        }
        if (already) continue;
        if (!candidates.length) return { status: "no_opposing_boundary", forced, tile, face };
        if (candidates.length === 1) { choice = { tile, face, origin, target: candidates[0] }; break; }
        if (!split || candidates.length < split.candidates.length) split = { tile, face, origin, candidates };
      }
    }
    if (!choice) return { status: "consistent_boundaries", forced, split };
    const { origin, target } = choice;
    imposeBefore(origin, target);
    imposeBefore(target, origin);
    forced.push(choice);
    if (strict.some((row, node) => row & bits[node])) throw new Error("previously compatible equality creates positive cycle");
  }
}
