// Run from a math-work clone containing the principal and signed-color support refs.
// This audits the committed numerical component receipts, including exact row
// correspondence between every remaining quadrant profile and its terminal refutation.
import {
  execFileSync
} from 'node:child_process';
const root = 'research/math-fleet/workers/w9061613/';
const inputs = {
  "geom9": [
    "71e59ccccb4594e228f114d0a84f301cbf07c859",
    "nine/corner-classification.json"
  ],
  "nine6": [
    "c91bed1fe01baf6d7a1173bdb5afa1dceafc78b3",
    "nine/multiple-six-results.json"
  ],
  "seventeen": [
    "fae4cba99173eb806a4a30c3592733f0f179e271",
    "finite/seventeen-sectors.json"
  ],
  "eighteen": [
    "3b8929bdfda1fbafe200df6694db12325c0207fd",
    "signed-colors/finite18/replay.json"
  ],
  "small9": [
    "b7130a2a508d12ad7c20b6600a766ca836863e31",
    "finite/small-nine-seams.json"
  ],
  "small10": [
    "492fb55e349ca0ba33ee413efc706f8cf5d8bb64",
    "finite/last-two-ten-sides.json"
  ],
  "mid10": [
    "57aff8ac5909e5ef0eee6aa96ef7da8006d79124",
    "finite/four-ten-sides.json"
  ],
  "odd10": [
    "30e97940b0b95c083282dbf9d08b5c43e5dbfcbb",
    "ten/odd-diagonal-results.json"
  ],
  "deep10": [
    "c31b59a4f262ca1fbee5931003a8608d7ad8626d",
    "ten/deep-ten-results.json"
  ],
  "doubles10": [
    "b72c79189d862f2e55b101868824c99683c5434c",
    "signed-colors/profiles/exclude-four-double-ten.json"
  ],
  "short11": [
    "4a025a47795833833d582c99a226bdbfbd2583af",
    "finite/eleven-sectors-19-21-24.json"
  ],
  "short26": [
    "9d7029ff4b8cc4697df56b5b7d3473237b82e551",
    "finite/eleven-sectors-26.json"
  ],
  "short29": [
    "fae4cba99173eb806a4a30c3592733f0f179e271",
    "finite/eleven-sectors-29.json"
  ],
  "doubles11": [
    "e5ba435e39c6cf923f5f4671b6cf993cf3ceb096",
    "signed-colors/profiles/exclude-four-double-eleven.json"
  ],
  "one11": [
    "c5bdeeee9850863077b7e6d10dfc499e0fa7296b",
    "signed-colors/profiles/exclude-one-triple-eleven.json"
  ],
  "two11": [
    "272f419c0a37ed47416ea5ae2c0f221013f823d8",
    "eleven/two-triples-loose-results.json"
  ],
  "three11": [
    "646f131b0ad7aeae743431c4ff5b734ccba2c062",
    "eleven/three-triple-results.json"
  ],
  "mid11": [
    "aea734f9458fb07fd97426111b13431b258fc4fd",
    "finite/medium-eleven-strips.json"
  ],
  "triples": [
    "6d28e3e6a13ce452db9cc591a5153d6db7750cbe",
    "nine/triple-classification.json"
  ],
  "quads": [
    "d66e0f5aec493975fa7e887450730c10627317a9",
    "eleven/fifteen-four-hole-patterns.json"
  ],
  "quad31": [
    "47552209e643775c31c46c79fe3f99c62f16cd36",
    "eleven/quadruple-widths-31-41.json"
  ],
  "quad44": [
    "95c829423a94eaa6f9b8fed64965eefda984b135",
    "eleven/quadruple-widths-44-54.json"
  ],
  "quad56": [
    "d824c22f0ba8f2595004811ad4d7c822b8307c1a",
    "eleven/quadruple-widths-56-66.json"
  ],
  "quad84": [
    "4c7aee16aba2f0e8d304d19a4216a5278c7b14b4",
    "eleven/quadruple-84.json"
  ],
  "quadOther": [
    "f4e73e396e195d505f159553b9125e5a28698b26",
    "eleven/quadruple-nonzero.json"
  ],
  "j36": [
    "b81ad54b1eabbe0b94ff3192a4e58ba14e4e9225",
    "eleven/quadruple-terminal-36.json"
  ],
  "j54": [
    "0fa52cede30678288a6c095f11bd5b4c19d7e2a3",
    "eleven/quadruple-terminal-54.json"
  ],
  "j66": [
    "d7a51796e48f112a80a6dcf52b8e76c7882aca5d",
    "eleven/quadruple-terminal-66.json"
  ],
  "j84": [
    "f28eb08fb26fb2bca7740895e7deb8fd8e36bc5c",
    "eleven/quadruple-terminal-84.json"
  ]
};

function audit(a) {
  function requireThat(test, message) {
    if (!test) throw Error(message);
  }

  function same(name, got, want) {
    requireThat(JSON.stringify(got) === JSON.stringify(want), name + ' mismatch');
  }

  function admissible(h, stop) {
    const values = [];
    for (let n = 17; n < stop; n++)
      if ((n * n - h) % 5 === 0) values.push(n);
    return values;
  }
  const short9 = admissible(9, 30),
    short10 = admissible(10, 50),
    short11 = admissible(11, 68);
  same('ordinary nine-corner census', a.geom9.nine_feasible_pairs.length, 46);
  same('ordinary fifteen-corner census', a.geom9.fifteen_feasible_pairs.length, 4);
  same('triple census', [a.triples.tested, a.triples.triples.length], [91944, 576]);
  same('quadruple census', [a.quads.tested, a.quads.patterns.length], [651645, 32339]);
  const ordinary = a.deep10.result.ordinary;
  same('ordinary period', ordinary.cycle, [40, 46]);
  requireThat(ordinary.table.length === 6 && ordinary.table.every(mask => mask.length === 4 &&
    mask.every((v, i) => !(v && mask[i ^ 1]))), 'ordinary corner has two clean perpendicular edges');
  requireThat(a.nine6.all_widths_excluded, 'independent zero-residue nine-hole replay');
  same('small nine sides', [17, 18, ...a.small9.result.reports.map(x => x.n)], short9);
  requireThat(a.seventeen.reports.length === 68 && a.seventeen.reports.every(x => !x.live), '17-square sectors');
  requireThat(a.eighteen.searches.length === 8 && a.eighteen.searches.every(x => x.nodes > 0 && x.nodes === x
      .pivots.length),
    '18-square physical pivot traversals');
  requireThat(a.small9.result.reports.every(x => x.candidates.length === 0), 'other small nine-hole joints');
  const middle10 = a.mid10.r.pairsOfTriples;
  same('small ten sides', [...a.small10.cases.map(x => x.n), ...middle10.map(x => x.n)], short10);
  requireThat(a.small10.cases.every(x => !x.ordinary.length && Object.values(x.cases).every(q => !q.length)),
    'small ten-hole sectors');
  requireThat(middle10.every(x => x.rows.every(q => !q.length)) && !a.mid10.r.forty.accepted.length,
    'middle ten-hole strips');
  requireThat(a.doubles10.allExcluded && a.odd10.checks22.both_unsatisfiable, 'large ten-hole components');
  same('odd signed survivors', a.odd10.classes.map(x => x.after_signed_parity), [0, 2, 0]);
  for (const n of [60, 90]) {
    const z = a.deep10.result;
    same('ten-hole two-triple residual ' + n, z.two[n].at(-1).counts, [0, 0]);
    requireThat(z.one[n].log.at(-1).at(-1) === 0, 'one triple ten-hole joint ' + n);
  }
  const initial11 = [...a.short11.results.map(x => ({
      n: x.n,
      cases: x.results
    })),
    ...[a.short26, a.short29].map(x => ({
      n: x.n,
      cases: x.reports
    }))
  ];
  same('small eleven sides', [...initial11.map(x => x.n), ...a.mid11.records.map(x => x.n)], short11);
  requireThat(initial11.every(x => x.cases.length === (x.n % 2 ? 20 : 5) && x.cases.every(v => !v.live)),
    'small eleven sectors');
  requireThat(a.doubles11.allExcluded && a.one11.allExcluded, 'supporting eleven-hole closures');
  const stable = [84, 79, 74, 69, 76, 71];
  same('three-triple representatives', a.three11.result.map(x => x.n), stable);
  requireThat(a.three11.result.every(x => x.ledger.at(-1).count === 0 && x.ledger.every(v => !v.stats?.unstable)),
    'stable three-triple histories');
  same('two-triple representatives', a.two11.representatives.map(x => x.n), stable);
  const proof2 = a.two11.representatives.flatMap(x => x.proofs);
  requireThat(proof2.length === 87 && proof2.every(q => !q.ok && q.period && q.log.at(-1).at(-1) === 0),
    'large two-triple joints');
  requireThat(a.mid11.records.every(x => x.ledger.at(-1)[1] === 0 && x.proofs.every(p => p.log.at(-1).at(-1) ===
      0)),
    'finite mixed-triple joints');
  const quadFinite = [...a.quad31.rr, ...a.quad44.rr, ...a.quad56.rr];
  same('middle four-hole widths', quadFinite.map(r => r.n), short11.filter(n => n >= 30));
  const quadStable = [a.quad84.r, ...a.quadOther.rr];
  same('stable quadruple residues', quadStable.map(v => v.n % 6).sort(), [0, 1, 2, 3, 4, 5]);
  requireThat(quadStable.every(r => r.ledger.every(row => row[4] === 0)), 'unstable quadruple prefix');
  const terminals = new Map([a.j36, a.j54, a.j66, a.j84].map(v => [v.n, v]));
  for (const q of [...quadFinite, ...quadStable]) {
    const expected = [
      ...q.one.flatMap(([i, x, y, z, ...cells]) => cells.map(c => ['one', [i, x, y, z, c]])),
      ...q.diag.map(row => ['diag', row]), ...q.adj.map(row => ['adj', row])
    ];
    const t = terminals.get(q.n)?.results || [];
    same('quadruple terminal row coverage ' + q.n, t.map(v => [v.case, v.row]), expected);
    requireThat(t.every(v => !v.ok && !v.unstable.length && v.log.at(-1).at(-1) === 0),
      'nonempty quadruple joint ' + q.n);
  }
  same('periodic arc comparisons', a.j84.results.reduce((z, v) => z + v.periodChecks, 0), 86);
  return {
    problem: 'oeis-a214294.R2.H2',
    status: 'NUMERICAL_COMPONENT_COVERAGE_COMPLETE',
    kernel_status: 'Full registered Lean theorem is still open.',
    finite: {
      9: short9,
      10: short10,
      11: short11
    },
    infinite_from: {
      9: 30,
      10: 50,
      11: 68
    },
    geometry: {
      ordinary_nine: 46,
      ordinary_fifteen: 4,
      three_hole_fifteen: 576,
      four_hole_fifteen: 32339
    },
    final_periodic_candidates: 19,
    final_periodic_rejections: 19,
    final_periodic_frontier_equalities: 86
  };
}
const values = Object.fromEntries(Object.entries(inputs).map(([name, [commit, path]]) => {
  const data = execFileSync('git', ['show', commit + ':' + root + path], {
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024
  });
  return [name, JSON.parse(data)];
}));
console.log(JSON.stringify(audit(values), null, 2));
