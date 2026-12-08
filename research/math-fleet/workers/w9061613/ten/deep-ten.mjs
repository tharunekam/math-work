// Run: node deep-ten.mjs WORKER_ROOT SUPPORT_PROFILES_DIRECTORY
// SUPPORT_PROFILES_DIRECTORY uses signed-transfer.mjs at 95833194280b88e971e26578d7dbe516c773490a,
// joint-corners.mjs at c6b41d436b042ce5f6b03865cdd9fe9ec4d15d3f, and
// exclude-four-double-ten.json at b72c79189d862f2e55b101868824c99683c5434c.
import fs from 'node:fs';
import path from 'node:path';
import {
  pathToFileURL
} from 'node:url';
const [root, support] = process.argv.slice(2);
const read = name => JSON.parse(fs.readFileSync(name, 'utf8'));
const {
  strip,
  pairs,
  ordinaryEdges
} = await import(pathToFileURL(path.resolve(support, 'signed-transfer.mjs')));
const {
  cornerJoints,
  filterJoint
} = await import(pathToFileURL(path.resolve(support, 'joint-corners.mjs')));
const supportReceipt = read(path.resolve(support, 'exclude-four-double-ten.json'));
const triples = read(path.resolve(root, 'nine/triple-classification.json')).triples;
const first = read(path.resolve(root, 'ten/one-loose-results.json')).multiples_of_30;
const two = read(path.resolve(root, 'ten/two-triple-results.json')).rows[1].answers;
const transpose = a => a.map(([x, y]) => [y, x]);
const same = (a, b) => a.size === b.size && [...a].every(k => b.has(k));

function intersect(a, b) {
  for (const x of a)
    if (b.has(x)) return true;
  return false;
}

function assert(x, message) {
  if (!x) throw Error(message);
}

// A corner filled by the same tiles launches both strips. Separate strip margins provide
// an inexpensive necessary condition; the last one-triple orbit needs the joint requirement.
function cleanComparator(depth, n) {
  const z = strip(depth),
    left = new Map(),
    right = new Map(),
    cache = new Map();
  let unstable = 0;

  function name(points, axis) {
    const p = axis ? transpose(points) : points.slice();
    return JSON.stringify(p.filter(q => q[1] < depth).sort((a, b) => a[0] - b[0] || a[1] - b[1]));
  }

  function fromLeft(a) {
    if (!left.has(a)) {
      let current = z.prefix(JSON.parse(a), 15);
      for (let k = 15; k < n - 17; k++) current = z.next(current, 0);
      let future = current;
      for (let k = 0; k < 6; k++) future = z.next(future, 0);
      if (!same(current, future)) unstable++;
      left.set(a, current);
    }
    return left.get(a);
  }

  function join(p, q, axis) {
    let a = name(p, axis),
      b = name(q, axis);
    if (a > b)[a, b] = [b, a];
    const key = a + ';' + b;
    if (!cache.has(key)) {
      if (!right.has(b)) right.set(b, z.partners(z.prefix(JSON.parse(b), 15)));
      cache.set(key, intersect(fromLeft(a), right.get(b)));
    }
    return cache.get(key);
  }
  return {
    join,
    stats: () => ({
      left: left.size,
      right: right.size,
      edges: cache.size,
      unstable
    })
  };
}
const ordinary = ordinaryEdges(15, pairs);
for (const row of ordinary.table)
  for (let t = 0; t < 4; t++)
    assert(!(row[t] && row[t ^ 1]), 'single four-hole corner obstruction failed');
let one = [];
for (const row of first) {
  const [i, ne, sw, se, r, c] = row, masks = ordinary.table[0];
  const edges = [
    [sw ^ 1, se ^ 1],
    [ne, se]
  ];
  const dirty = edges.flatMap(([a, b], k) => masks[a] & (1 << b) ? [] : [k]);
  assert(dirty.length === 1, 'expected one forced ordinary dirty edge');
  const k = dirty[0],
    [a, b] = edges[k];
  const choices = supportReceipt.splitAtHoleDepth15.choices[[60, a, b].join(':')];
  assert(choices, 'missing split-at-hole table');
  if (choices.some(([x, y]) => k === 0 ? 5 - y % 6 === r && x === c : x === r && 5 - y % 6 === c)) one.push(row);
}
assert(one.length === 24, 'ordinary dirty edge residue mismatch');
let final = {
  two: {},
  one: {},
  ordinary
};
for (const n of [60, 90]) {
  let rows = two.map(v => v.rows);
  final.two[n] = [];
  for (const d of [7, 9, 11, 13, 15]) {
    const test = cleanComparator(d, n);
    rows = rows.map((table, mode) => table.filter(([a, b, i, j]) => {
      const [nw, ne, sw, se] = mode === 0 ? [triples[a], pairs[i], pairs[j], triples[b]] :
        [triples[a], triples[b], pairs[i], pairs[j]];
      return test.join(sw, se, 1) && test.join(ne, se, 0) && test.join(nw, ne, 1) && test.join(nw, sw, 0);
    }));
    const stats = test.stats();
    if (n === 90) assert(!stats.unstable, 'unproved tail period');
    final.two[n].push({
      d,
      counts: rows.map(t => t.length),
      stats
    });
  }
  assert(!rows[0].length && !rows[1].length, 'two-triple profiles remain');
  const test = cleanComparator(15, n);
  const survivors = one.filter(([i, ne, sw]) => test.join(triples[i], pairs[ne], 1) && test.join(triples[i], pairs[
    sw], 0));
  assert(JSON.stringify(survivors.map(s => s[0])) === '[451,539]', 'unexpected one-hole orbit');
  if (n === 90) assert(!test.stats().unstable, 'one-triple tail not periodic');
  const corners = [triples[451], pairs[1], pairs[2]].map(p => cornerJoints(p));
  const control = {
    z: strip(15),
    memo: new Map(),
    checkPeriod: n === 90,
    unstable: [],
    periodChecks: 0
  };
  const out = filterJoint(n, [0, 1, 1, 2], [
    [],
    [],
    [],
    [
      [4, 2]
    ]
  ], corners, control);
  assert(!out.possible && !control.unstable.length, 'joint or period failed');
  final.one[n] = {
    survivors,
    stats: test.stats(),
    cornerCounts: corners.map(j => j.joints.length),
    log: out.log,
    periodChecks: control.periodChecks
  };
}
console.log(JSON.stringify(final));
