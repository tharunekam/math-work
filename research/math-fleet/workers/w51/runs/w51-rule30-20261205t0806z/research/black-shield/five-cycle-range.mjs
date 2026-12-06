export function follow(rows, center, width) {
  const high = 2 ** (width - 1);
  const mask = 2 ** width - 1;
  const result = new Set();
  for (const x of rows) {
    const y = (((x << 1) | center) ^ (x | (x >>> 1))) & mask;
    result.add(y);
    if ((x & high) === 0) result.add(y ^ high);
  }
  return Array.from(result);
}

function gapDriver(gaps) {
  return gaps.flatMap(gap => [0, ...Array(gap).fill(1)]);
}

function driven(rows, gaps, width) {
  for (const c of gapDriver(gaps)) rows = follow(rows, c, width);
  return rows;
}

export function repeatRange(width, suffixes, low, high, maxCycles, diagram) {
  const starts = new Map();
  const needed = new Set();
  for (const suffix of suffixes) {
    const length = suffix.reduce((sum, gap) => sum + gap, suffix.length);
    for (let bound = low; bound <= high; bound++) needed.add(bound - length);
  }
  const last = Math.max(...needed);
  let root = diagram.all;
  for (let t = 0; t <= last; t++) {
    if (needed.has(t)) starts.set(t, diagram.values(root));
    if (t < last) root = diagram.step(root, 1);
  }
  const records = [];
  for (const suffix of suffixes) {
    const length = suffix.reduce((sum, gap) => sum + gap, suffix.length);
    for (let bound = low; bound <= high; bound++) {
      const first = bound - length;
      const gaps = [first, ...suffix];
      let rows = driven(starts.get(first), suffix, width);
      let fixed = rows.every(row => (row & 1) === (rows[0] & 1));
      let cycles = 1;
      if (!fixed) {
        while (cycles < maxCycles) {
          const next = driven(rows, gaps, width);
          cycles++;
          const unchanged = next.length === rows.length;
          rows = next;
          fixed = rows.every(row => (row & 1) === (rows[0] & 1));
          if (fixed || unchanged) break;
        }
      }
      records.push({
        gaps, period: bound + 1, cycles,
        value: fixed ? rows[0] & 1 : -1, stable_rows: rows.length
      });
      // A one-pass readout persists after any additional leading black
      // ticks. A second-cycle result applies to this precise period only.
      if (fixed && cycles === 1) break;
    }
  }
  return records;
}

export function phaseComponents(width, gaps, diagram) {
  const period = gaps.reduce((sum, gap) => sum + gap, gaps.length);
  const word = gapDriver(gaps);
  const size = 2 ** width;
  const mask = size - 1;
  let black = diagram.all;
  for (let t = 0; t < gaps[0]; t++) black = diagram.step(black, 1);
  let start = driven(diagram.values(black), gaps.slice(1), width);
  let phases;
  // Successive whole-period images form a descending finite sequence.
  for (;;) {
    let current = start;
    const nextPhases = [];
    for (const c of word) {
      nextPhases.push(current);
      current = follow(current, c, width);
    }
    if (current.length === start.length) {
      phases = nextPhases;
      break;
    }
    if (current.length > start.length) throw Error('Non-descending whole-period image');
    start = current;
  }

  let vertices = 0;
  const offsets = phases.map(rows => {
    const first = vertices;
    vertices += rows.length;
    return first;
  });
  const edges = new Uint32Array(2 * vertices);
  for (let phase = 0; phase < period; phase++) {
    const next = (phase + 1) % period;
    const indices = new Map(phases[next].map((row, i) => [row, offsets[next] + i]));
    for (const [i, row] of phases[phase].entries()) {
      for (let exterior = 0; exterior <= 1; exterior++) {
        const y = (((row << 1) | word[phase]) ^ (row | ((row + size * exterior) >>> 1))) & mask;
        const destination = indices.get(y);
        if (destination === undefined) throw Error('A free-boundary successor is absent');
        edges[2 * (offsets[phase] + i) + exterior] = destination;
      }
    }
  }

  // Iterative Tarjan traversal, including every possible boundary edge.
  const first = new Uint32Array(vertices);
  const low = new Uint32Array(vertices);
  const active = new Uint8Array(vertices);
  const component = new Uint32Array(vertices);
  const stack = [], path = [], cursor = [], sizes = [];
  let visited = 0;
  function enter(v) {
    first[v] = low[v] = ++visited;
    active[v] = 1;
    stack.push(v);
    path.push(v);
    cursor.push(0);
  }
  for (let start = 0; start < vertices; start++) {
    if (first[start]) continue;
    enter(start);
    while (path.length) {
      const i = path.length - 1, v = path[i];
      if (cursor[i] < 2) {
        const w = edges[2 * v + cursor[i]++];
        if (!first[w]) enter(w);
        else if (active[w]) low[v] = Math.min(low[v], first[w]);
        continue;
      }
      path.pop();
      cursor.pop();
      if (path.length) low[path.at(-1)] = Math.min(low[path.at(-1)], low[v]);
      if (low[v] !== first[v]) continue;
      let w, count = 0;
      do {
        w = stack.pop();
        component[w] = sizes.length;
        active[w] = 0;
        count++;
      } while (w !== v);
      sizes.push(count);
    }
  }
  return {period, word, phases, vertices, offsets, edges, sizes, component};
}

export function recurrentGraph(width, gaps, diagram) {
  const {period, word, phases, vertices, offsets, edges, sizes, component} = phaseComponents(width, gaps, diagram);
  // The proof needs a decreasing rank and fixed labels on rank-preserving
  // edges, not a particular SCC algorithm. Validate those two properties
  // directly on every stored physical transition.
  const rankLabels = new Map();
  let strict = 0, equal = 0, rankFingerprint = 2166136261;
  for (let phase = 0; phase < period; phase++) {
    for (const [i, row] of phases[phase].entries()) {
      const v = offsets[phase] + i, rank = component[v];
      for (let exterior = 0; exterior <= 1; exterior++) {
        const w = edges[2 * v + exterior], destRank = component[w];
        if (destRank > rank) throw Error('An edge increases the assigned rank');
        if (destRank < rank) strict++;
        else {
          equal++;
          const key = rank * period + phase, observed = word[phase] | (row & 1);
          const prior = rankLabels.get(key);
          if (prior !== undefined && prior !== observed) throw Error('Mixed masked output on equal rank');
          rankLabels.set(key, observed);
        }
        rankFingerprint = Math.imul(rankFingerprint ^ rank, 16777619) >>> 0;
        rankFingerprint = Math.imul(rankFingerprint ^ destRank, 16777619) >>> 0;
      }
    }
  }
  const white = [];
  for (let phase = 0; phase < period; phase++) {
    if (word[phase]) continue;
    const observed = new Map();
    for (const [i, row] of phases[phase].entries()) {
      const v = offsets[phase] + i, c = component[v];
      if (sizes[c] > 1 || edges[2 * v] === v || edges[2 * v + 1] === v) {
        observed.set(c, (observed.get(c) || 0) | (1 << (row & 1)));
      }
    }
    white.push({
      index: phase,
      uniform: Array.from(observed).filter(([, bits]) => bits !== 3)
        .map(([c, bits]) => [sizes[c], bits - 1]),
      mixed: Array.from(observed).filter(([, bits]) => bits === 3).map(([c]) => sizes[c])
    });
  }
  return {
    K: width, gaps, period, vertices, all_components: sizes.length,
    recurrent: sizes.filter(n => n > 1).length, phase_edges: 2 * vertices,
    white_observations: white, rank_edges: {strict, equal, labels: rankLabels.size, fingerprint: rankFingerprint.toString(16)}
  };
}
