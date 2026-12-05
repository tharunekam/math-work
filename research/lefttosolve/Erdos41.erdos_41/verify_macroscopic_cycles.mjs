// Exact integer witnesses for MacroscopicSharedEnvelope.md.

function schedulePaths(paths, nodes) {
  function gcd(a, b) {
    return b === 0 ? a : gcd(b, a % b);
  }
  const lengths = Array.from({ length: paths }, (_, i) =>
    Math.floor(nodes / paths) + (i < nodes % paths ? 1 : 0));
  const multiple = lengths.reduce((a, b) => a * b / gcd(a, b), 1);
  const span = nodes * multiple;
  const displacement = paths * multiple;
  const remaining = [];
  for (let i = 0; i < paths; i++) {
    for (let j = 0; j < lengths[i]; j++) {
      remaining.push({ path: i, increment: displacement - span / lengths[i] });
    }
  }
  const schedule = [];
  let level = 0;
  while (remaining.length) {
    let index = remaining.findIndex(event => level < 0 ? event.increment > 0 : event.increment < 0);
    if (index === -1) index = 0;
    const [event] = remaining.splice(index, 1);
    level += event.increment;
    schedule.push({ ...event, height: level });
  }
  if (level !== 0) throw new Error("The horizontal cycle did not close");
  const offset = Math.min(0, ...schedule.map(event => event.height));
  const edges = schedule.map((event, i) => ({
    from: i, to: (i + 1) % nodes, height: event.height - offset, vertical: false
  }));
  let anchor;
  for (let i = 0; i < paths; i++) {
    const pathNodes = schedule.flatMap((event, j) => event.path === i ? [j] : []);
    const withReservoir = [nodes, ...pathNodes, nodes];
    for (let j = 0; j < withReservoir.length - 1; j++) {
      if (i === 0 && j === 0) anchor = edges.length;
      edges.push({
        from: withReservoir[j], to: withReservoir[j + 1],
        height: j * span / lengths[i], vertical: true
      });
    }
  }
  for (let node = 0; node < nodes; node++) {
    const flux = edges.reduce((total, edge) => total
      + (edge.from === node ? edge.height : 0)
      - (edge.to === node ? edge.height : 0), 0);
    if (flux !== displacement) throw new Error("Wrong displacement at a record");
  }
  if (edges.some(edge => edge.height < 0 || edge.height > span)) throw new Error("Invalid height");
  return { edges, anchor, displacement };
}

function fundamentalCycles(edges, nodes, anchor) {
  const tree = new Set([...Array(nodes - 1).keys(), anchor]);
  const neighbors = Array.from({ length: nodes + 1 }, () => []);
  for (const id of tree) {
    const edge = edges[id];
    neighbors[edge.from].push([edge.to, id, 1]);
    neighbors[edge.to].push([edge.from, id, -1]);
  }
  const cycles = [];
  for (let chord = 0; chord < edges.length; chord++) {
    if (tree.has(chord)) continue;
    const { from, to } = edges[chord];
    const stack = [[to, []]];
    const seen = new Set([to]);
    let returnPath;
    while (stack.length) {
      const [current, path] = stack.pop();
      if (current === from) {
        returnPath = path;
        break;
      }
      for (const [next, edge, orientation] of neighbors[current]) {
        if (seen.has(next)) continue;
        seen.add(next);
        stack.push([next, [...path, [edge, orientation]]]);
      }
    }
    if (!returnPath) throw new Error("The chosen tree was disconnected");
    cycles.push([[chord, 1], ...returnPath]);
  }
  return cycles;
}

function verifyCycle(paths, nodes, copies, radix) {
  if (paths < 2 || paths > nodes) throw new Error("Expected 2 <= paths <= nodes");
  const { edges, anchor, displacement } = schedulePaths(paths, nodes);
  const cycles = fundamentalCycles(edges, nodes, anchor);
  const base = BigInt(radix);
  const high = base ** BigInt(3 * copies * cycles.length);
  const shift = BigInt(displacement) * high;
  const colors = [[], [], []];
  let coordinate = 1n;
  for (const [horizontal, vertical] of [[0, 1], [1, 2], [2, 0]]) {
    for (let copy = 0; copy < copies; copy++) {
      const tags = Array(edges.length).fill(0n);
      for (const cycle of cycles) {
        for (const [edge, direction] of cycle) tags[edge] += BigInt(direction) * coordinate;
        coordinate *= base;
      }
      for (let i = 0; i < edges.length; i++) {
        const edge = edges[i];
        const value = BigInt(1 + edge.height) * high + tags[i];
        colors[edge.vertical ? vertical : horizontal].push(value);
      }
    }
  }
  const points = colors.flat();
  const pointSet = new Set(points);
  const size = (2 * nodes + paths) * copies;
  if (pointSet.size !== 3 * size || colors.some(color => color.length !== size)) {
    throw new Error("The three color families do not have the predicted cardinalities");
  }
  if (points.some(x => pointSet.has(x + shift))) throw new Error("The shift is a single difference");
  const triples = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const sum = points[i] + points[j] + points[k];
        if (triples.has(sum)) throw new Error("Distinct unordered triples share a sum");
        triples.add(sum);
      }
    }
  }
  const rows = new Map();
  for (const x of colors[0]) {
    for (const y of colors[1]) {
      for (const z of colors[2]) rows.set(x + y + z, [x, y, z]);
    }
  }
  let shared = 0;
  let translates = 0;
  for (const [sum, row] of rows) {
    const other = rows.get(sum + shift);
    if (!other) continue;
    translates++;
    if (row.some((x, i) => x === other[i])) shared++;
  }
  if (translates !== shared || shared !== 3 * nodes * copies * size) {
    throw new Error("The exact translated-triple prediction fails");
  }
  const spans = colors.map(color => {
    const sorted = [...color].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    return sorted[sorted.length - 1] - sorted[0];
  });
  const diameter = spans.reduce((a, b) => a > b ? a : b);
  if (BigInt(shared) * (2n * diameter + shift) > 3n * BigInt(size) ** 2n * diameter) {
    throw new Error("The diameter bound fails");
  }
  return { paths, nodes, copies, colorSize: size, unorderedTriples: triples.size, shared };
}

const cases = [[2,2,1,48],[2,3,1,48],[2,5,1,56],[3,4,1,56],[3,5,1,64],[4,7,1,64],[5,8,1,64],[7,9,1,72],[2,3,2,72],[2,11,1,64]];
for (const parameters of cases) console.log(JSON.stringify(verifyCycle(...parameters)));
