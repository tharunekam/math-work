function enumerateMarks() {
  const result = [];
  function visit(values, counts) {
    if (values.length === 6) { result.push(values); return; }
    for (let c = 0; c <= counts.length; ++c) {
      if (counts[c] === 2) continue;
      const next = counts.slice();
      next[c] = (next[c] || 0) + 1;
      visit([...values, c + 1], next);
    }
  }
  visit([], []);
  return result;
}

const edges = [];
for (let j = 1; j < 6; ++j) for (let i = 0; i < j; ++i) edges.push([i,j]);
const first = [[0,1],[2,3],[4,5]], second = [[1,2],[3,4],[0,5]];
const edgeId = ([i,j]) => j * (j-1) / 2 + i;

function choices(marks, matching, nextUnused) {
  const choices = [nextUnused];
  for (const [i,j] of matching)
    if (marks[i] === marks[j]) choices.push(marks[i]);
  return choices;
}

function exact(marks, fixed, limit, includeFull, report) {
  const values = edges.map(([i,j]) => marks[i] === marks[j] ? marks[i] : -1);
  const reserved = new Set(fixed.map(x => x.color));
  if (reserved.size !== fixed.length) return;
  const nextUnused = 1 + Math.max(...marks, ...reserved);
  if (nextUnused - 1 > limit) return;
  for (const {matching,color} of fixed) {
    for (const p of matching) {
      const [i,j] = p, e = edgeId(p);
      if (values[e] >= 0 && values[e] !== color) return;
      if (marks[i] !== marks[j] && (color === marks[i] || color === marks[j])) return;
      values[e] = color;
    }
    if (edges.some((p,e) => values[e] === color && !matching.some(t => edgeId(t) === e))) return;
  }
  const close = edges.map(() => []);
  function good(palette, wanted) {
    let parity = 0;
    for (; palette; palette &= palette - 1) parity ^= 1;
    return parity === wanted;
  }
  for (let mask = 1; mask < 64; ++mask) {
    if (mask === 63 && !includeFull) continue;
    let count = 0, use = 0;
    for (let i = 0; i < 6; ++i) if (mask >> i & 1) { count++; use |= 1 << marks[i]; }
    if (count < 3) continue;
    const rest = [];
    for (const [e,[i,j]] of edges.entries()) if ((mask >> i & 1) && (mask >> j & 1)) {
      if (values[e] < 0) rest.push(e); else use |= 1 << values[e];
    }
    const wanted = (count * (count + 1) / 2 + (mask === 63 ? 1 : 0)) % 2;
    if (rest.length) close[rest.at(-1)].push({use,rest,wanted});
    else if (!good(use,wanted)) return;
  }
  const open = edges.map((_,i)=>i).filter(i => values[i] < 0);
  function recur(t, fresh) {
    report.nodes++;
    if (t === open.length) {
      report.solutions.push({marks: marks.slice(), edges: values.slice()});
      return;
    }
    const pos = open[t], [i,j] = edges[pos];
    for (let color = 1; color <= Math.min(limit, fresh); ++color) {
      if (reserved.has(color) || color === marks[i] || color === marks[j]) continue;
      values[pos] = color;
      if (close[pos].every(({use,rest,wanted}) => {
        for (const k of rest) use |= 1 << values[k];
        return good(use,wanted);
      })) recur(t+1, Math.max(fresh, color+1));
    }
    values[pos] = -1;
  }
  recur(0, nextUnused);
}

const report = {properCycle: {tried:0, nodes:0, solutions:[]},
                highSix: {tried:0, nodes:0, solutions:[]}};
for (const marks of enumerateMarks()) {
  const unused = 1 + Math.max(...marks);
  for (const c of choices(marks, first, unused)) {
    report.highSix.tried++;
    exact(marks, [{matching:first,color:c}], 8, true, report.highSix);
  }
  for (const c of choices(marks, second, unused + 1)) {
    report.properCycle.tried++;
    exact(marks, [{matching:first,color:unused},{matching:second,color:c}],
          21, false, report.properCycle);
  }
}
if (report.properCycle.solutions.length !== 1 || report.highSix.solutions.length !== 0)
  throw Error("matching-restricted six-anchor enumeration");
const unique = report.properCycle.solutions[0];
if (new Set(unique.marks).size !== 6 || new Set([...unique.marks, ...unique.edges]).size !== 10)
  throw Error("exceptional six-anchor palette");
console.log(JSON.stringify(report, null, 2));
