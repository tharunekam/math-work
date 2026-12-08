// node quadruple-terminal.mjs WORKER_ROOT SUPPORT_PROFILES_DIRECTORY SURVIVOR_JSON SIDE [--period]
import fs from 'node:fs';
import path from 'node:path';
import {
  pathToFileURL
} from 'node:url';
const [root, helpers, dataPath, side, mode] = process.argv.slice(2);
const {
  strip,
  pairs
} = await import(pathToFileURL(path.resolve(helpers, 'signed-transfer.mjs')));
const {
  cornerJoints,
  filterJoint
} = await import(pathToFileURL(path.resolve(helpers, 'joint-corners.mjs')));
const read = name => JSON.parse(fs.readFileSync(name, 'utf8'));
const Q = read(path.resolve(root, 'eleven/fifteen-four-hole-patterns.json')).patterns.map(p => p.map(x => [
  Math.floor(x / 15), x % 15
]));
const T = read(path.resolve(root, 'nine/triple-classification.json')).triples;
const source = read(dataPath);
const raw = source.r || source.rr.find(v => v.n === Number(side)) || source;

function solveQuadTerminal(n, raw, Q, T, P, period) {
  const ordinary = n % 6 === 0 ? [8, 0, 0, 1] : n % 6 === 4 ? [4, 0, 1, 0] : [0, 0, 0, 0];
  const tasks = [];
  for (const [q, ne, sw, se, ...residues] of raw.one) {
    const edges = [
      [sw ^ 1, se ^ 1],
      [ne, se]
    ];
    const missing = edges.flatMap(([a, b], i) => ordinary[a] & (1 << b) ? [] : [i]);
    if (missing.length !== 1) throw Error('single loose hole is not forced to one ordinary edge');
    for (const val of residues) {
      const r = Math.floor(val / 6),
        c = val % 6,
        edge = missing[0],
        tags = [
          [],
          [],
          [],
          []
        ];
      tags[edge === 0 ? 1 : 3].push(edge === 0 ? [c, (n + 5 - r) % 6] : [r, (n + 5 - c) % 6]);
      tasks.push({
        case: 'one',
        row: [q, ne, sw, se, val],
        points: [Q[q], P[ne], P[sw], P[se]],
        tags
      });
    }
  }
  for (const [q, t, a, b] of raw.diag) tasks.push({
    case: 'diag',
    row: [q, t, a, b],
    points: [Q[q], P[a], P[b], T[t]],
    tags: [
      [],
      [],
      [],
      []
    ]
  });
  for (const [q, t, a, b] of raw.adj) tasks.push({
    case: 'adj',
    row: [q, t, a, b],
    points: [Q[q], T[t], P[a], P[b]],
    tags: [
      [],
      [],
      [],
      []
    ]
  });
  const results = [];
  for (const task of tasks) {
    const cache = new Map();
    const local = task.points.map(p => {
      const k = JSON.stringify(p);
      if (!cache.has(k)) cache.set(k, cornerJoints(p));
      return cache.get(k)
    });
    const ctl = {
      z: strip(15),
      memo: new Map(),
      checkPeriod: period,
      unstable: [],
      periodChecks: 0
    };
    const r = filterJoint(n, [0, 1, 2, 3], task.tags, local, ctl);
    results.push({
      case: task.case,
      row: task.row,
      tags: task.tags,
      domain: local.map(j => j.joints.length),
      ok: r.possible,
      log: r.log,
      periodChecks: ctl.periodChecks,
      unstable: ctl.unstable
    });
  }
  return {
    n,
    results
  };
}
const result = solveQuadTerminal(Number(side), raw, Q, T, pairs, mode === '--period');
console.log(JSON.stringify(result));
