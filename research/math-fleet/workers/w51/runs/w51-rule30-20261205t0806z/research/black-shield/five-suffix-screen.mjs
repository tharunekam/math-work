export function fiveSuffixes(table) {
  const words = [];
  for (const row of table.small) {
    for (const [b, cutoff] of row.pairs) {
      for (let a = 0; a < cutoff; a++) {
        // Once d reaches this value, the independently checked four-white
        // one-pass table already forces the same eastern readout.
        const first = 81 - (a + b + row.gap + 3);
        for (let d = 0; d < first; d++) words.push([d, a, b, row.gap]);
      }
    }
  }
  return words;
}

export function screen(width, suffixes, bound, makeDiagram) {
  const size = 2 ** width;
  const far = size / 2;
  const mask = size - 1;
  const seen = width <= 22 ? new Uint32Array(size) : null;
  let generation = 0;
  let visits = 0;

  function step(rows, color) {
    generation++;
    visits += rows.length;
    const unique = seen ? null : new Set();
    const result = [];
    function add(row) {
      if (seen) {
        if (seen[row] === generation) return;
        seen[row] = generation;
        result.push(row);
      } else {
        unique.add(row);
      }
    }
    for (const row of rows) {
      const next = (((row << 1) | color) ^ (row | (row >>> 1))) & mask;
      add(next);
      if ((row & far) === 0) add(next ^ far);
    }
    return seen ? result : Array.from(unique);
  }

  function afterGap(rows, gap) {
    let result = step(rows, 0);
    for (let i = 0; i < gap; i++) result = step(result, 1);
    return result;
  }

  const words = suffixes.map(gaps => [
    bound - gaps.reduce((total, gap) => total + gap, gaps.length), ...gaps
  ]);
  words.sort((a, b) => {
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] - b[i];
    return 0;
  });
  const required = new Set(words.map(word => word[0]));
  if (Math.min(...required) < 0) throw Error('The proposed bound is below the suffix length');
  const diagram = makeDiagram(width);
  const starts = new Map();
  let root = diagram.all;
  const last = Math.max(...required);
  for (let tick = 0; tick <= last; tick++) {
    if (required.has(tick)) starts.set(tick, diagram.values(root));
    if (tick < last) root = diagram.step(root, 1);
  }

  const unresolved = [];
  const cache = [];
  let previous = [];
  let fingerprint = 2166136261;
  for (const word of words) {
    let matched = 0;
    while (matched < word.length && word[matched] === previous[matched]) matched++;
    let rows;
    if (matched === 0) {
      cache[0] = rows = starts.get(word[0]);
      matched = 1;
    } else {
      rows = cache[matched - 1];
    }
    for (let i = matched; i < word.length; i++) {
      cache[i] = rows = afterGap(rows, word[i]);
    }
    const bit = rows[0] & 1;
    if (rows.some(row => (row & 1) !== bit)) unresolved.push(word);
    fingerprint = Math.imul(fingerprint ^ (4 * rows.length + bit), 16777619) >>> 0;
    previous = word;
  }
  return {
    unresolved,
    stats: {
      width, tested: words.length, forced: words.length - unresolved.length,
      remaining: unresolved.length, visited_rows: visits,
      fingerprint: fingerprint.toString(16).padStart(8, '0'),
      diagram_nodes: diagram.nodes(), diagram_frontiers: diagram.frontiers()
    }
  };
}
