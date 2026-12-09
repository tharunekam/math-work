'use strict';

function requireEqual(actual, expected, label) {
  if (JSON.stringify(actual) !== JSON.stringify(expected)) {
    throw new Error(label + ' mismatch');
  }
}

function addPolynomials(left, right, factor = 1n) {
  const result = new Map(left);
  for (const [term, coefficient] of right) {
    const sum = (result.get(term) || 0n) + factor * coefficient;
    if (sum === 0n) result.delete(term);
    else result.set(term, sum);
  }
  return result;
}

function multiplyPolynomials(left, right) {
  const result = new Map();
  for (const [leftTerm, leftCoefficient] of left) {
    for (const [rightTerm, rightCoefficient] of right) {
      const term = [...leftTerm.split(','), ...rightTerm.split(',')]
        .filter(Boolean).map(Number).sort((a, b) => a - b).join(',');
      const sum = (result.get(term) || 0n) + leftCoefficient * rightCoefficient;
      if (sum === 0n) result.delete(term);
      else result.set(term, sum);
    }
  }
  return result;
}

function determinant(matrix) {
  let result = new Map();
  const permutations = [
    [0, 1, 2, 1n], [1, 2, 0, 1n], [2, 0, 1, 1n],
    [2, 1, 0, -1n], [1, 0, 2, -1n], [0, 2, 1, -1n]
  ];
  for (const [a, b, c, sign] of permutations) {
    const product = multiplyPolynomials(
      multiplyPolynomials(matrix[0][a], matrix[1][b]), matrix[2][c]);
    result = addPolynomials(result, product, sign);
  }
  return result;
}

function checkGramCertificate(certificate) {
  const pairs = [];
  for (let a = 0; a < 10; a++) {
    for (let b = a + 1; b < 10; b++) pairs.push([a, b]);
  }
  const distanceRank = Array.from({ length: 10 }, () => Array(10).fill(-1));
  pairs.forEach(([a, b], index) => {
    distanceRank[a][b] = distanceRank[b][a] = Number(certificate.fullWord[index]) - 2;
  });
  const selectedRanks = [];
  for (let a = 0; a < 6; a++) {
    for (let b = a + 1; b < 6; b++) {
      selectedRanks.push(distanceRank[certificate.sites[a]][certificate.sites[b]]);
    }
  }
  requireEqual(selectedRanks.join(''), certificate.word, 'six-site restriction');

  const levels = Array.from({ length: 8 }, (_, index) =>
    new Map(Array.from({ length: index + 1 }, (_, gap) => [String(gap), 1n])));
  const distances = Array.from({ length: 6 }, () =>
    Array.from({ length: 6 }, () => new Map()));
  let position = 0;
  for (let a = 0; a < 6; a++) {
    for (let b = a + 1; b < 6; b++) {
      distances[a][b] = distances[b][a] = levels[selectedRanks[position++]];
    }
  }
  const entries = Array.from({ length: 6 }, (_, i) =>
    Array.from({ length: 6 }, (_, j) =>
      addPolynomials(addPolynomials(distances[0][i], distances[0][j]),
        distances[i][j], -1n)));

  const triples = [];
  for (let a = 1; a < 6; a++) {
    for (let b = a + 1; b < 6; b++) {
      for (let c = b + 1; c < 6; c++) triples.push([a, b, c]);
    }
  }
  const expectedMinors = [];
  for (let row = 0; row < triples.length; row++) {
    for (let column = 0; column <= row; column++) {
      expectedMinors.push({ row: triples[row], column: triples[column] });
    }
  }
  requireEqual(certificate.minors, expectedMinors, 'mixed-minor enumeration');
  requireEqual(certificate.multipliers.length, expectedMinors.length, 'multiplier count');

  let combination = new Map();
  certificate.minors.forEach(({ row, column }, index) => {
    const matrix = row.map(i => column.map(j => entries[i][j]));
    combination = addPolynomials(combination, determinant(matrix),
      BigInt(certificate.multipliers[index]));
  });
  const actual = [...combination].map(([term, coefficient]) =>
    [term, coefficient.toString()]).sort();
  const expected = [['2,6,7', '2'], ['2,7,7', '2']];
  requireEqual(actual, expected, 'positive Gram identity');
  return {
    sites: certificate.sites,
    pattern: certificate.word,
    minors: expectedMinors.length,
    nonzeroMultipliers: certificate.multipliers.filter(value => BigInt(value) !== 0n).length,
    identity: '2*g2*g7*(g6+g7)',
    coefficients: actual,
    arithmetic: 'BigInt polynomial coefficients'
  };
}

function checkCoverage(diagram, rows, expectedMasks) {
  const n = 10;
  const edge = (a, b) => n * Math.min(a, b) + Math.max(a, b);
  const diameterEdges = new Set(diagram.D.map(([a, b]) => edge(a, b)));
  const marks = diagram.marks;
  const markIndex = new Map(marks.map(([a, b], index) => [edge(a, b), index]));
  const permutations = [];
  for (let rotation = 0; rotation < n; rotation++) {
    for (const direction of [1, -1]) {
      const vertex = a => (a * direction + n + rotation) % n;
      if (!diagram.D.every(([a, b]) =>
        diameterEdges.has(edge(vertex(a), vertex(b))))) continue;
      const permutation = marks.map(([a, b]) =>
        markIndex.get(edge(vertex(a), vertex(b))));
      if (permutation.some(value => value === undefined)) {
        throw new Error('penultimate marks fail diameter symmetry');
      }
      permutations.push({ rotation, direction, permutation });
    }
  }
  requireEqual(permutations, diagram.permutations, 'diameter automorphisms');
  const rawMasks = rows.filter(row => row.survivors > 0).map(row => row.H);
  if (new Set(rawMasks).size !== rawMasks.length) throw new Error('duplicate input mask');
  const coverage = rawMasks.map(H => ({
    H,
    representative: Math.min(...permutations.map(({ permutation }) =>
      permutation.reduce((mask, image, index) =>
        mask | (((H >> index) & 1) << image), 0)))
  }));
  const representatives = [...new Set(coverage.map(row => row.representative))]
    .sort((a, b) => a - b);
  requireEqual(representatives, expectedMasks, 'canonical mask coverage');
  requireEqual(coverage, diagram.coverage, 'saved coverage witnesses');
  return { rawMasks: rawMasks.length, canonicalMasks: representatives.length };
}

function audit(bundle) {
  const summaries = [];
  for (const plan of bundle.plans) {
    const diagram = bundle.diagramMetadata.find(row => row.i === plan.i);
    const input = bundle.originalInputs.filter(row => row.i === plan.i)
      .flatMap(row => row.rows);
    const coverage = checkCoverage(diagram, input, plan.masks);
    const cases = bundle.cases.filter(row => row.i === plan.i)
      .sort((a, b) => a.H - b.H);
    requireEqual(cases.map(row => row.H), plan.masks, 'complete case list');
    const summary = {
      i: plan.i, source: plan.source, ...coverage,
      nodes: 0, expanded: 0, spawned: 0, frontier: 0, leaves: {}, words: []
    };
    for (const row of cases) {
      requireEqual([row.n, row.i, row.source], [10, plan.i, plan.source], 'case provenance');
      const state = row.state;
      requireEqual([state.n, state.i, state.initial], [10, plan.i, 1], 'state metadata');
      requireEqual(state.nodes + state.frontier.length,
        state.initial + state.spawned, 'frontier conservation');
      const leafCount = Object.values(state.leaves).reduce((a, b) => a + b, 0);
      requireEqual(state.nodes, state.expanded + state.words.length + leafCount,
        'node conservation');
      summary.nodes += state.nodes;
      summary.expanded += state.expanded;
      summary.spawned += state.spawned;
      summary.frontier += state.frontier.length;
      for (const [rule, count] of Object.entries(state.leaves)) {
        summary.leaves[rule] = (summary.leaves[rule] || 0) + count;
      }
      for (const word of state.words) summary.words.push({ H: row.H, word });
    }
    requireEqual(summary.frontier, 0, 'empty final frontier');
    const expectedWords = plan.i === 194 ? [] : [{
      H: 253, word: '357998764357998763589987378998678992456245242'
    }];
    requireEqual(summary.words, expectedWords, 'surviving words');
    summaries.push(summary);
  }
  requireEqual(summaries.map(row => row.nodes), [138571, 145866], 'total nodes');
  requireEqual(bundle.gramCertificate.fullWord, summaries[1].words[0].word,
    'remaining candidate');
  const gram = checkGramCertificate(bundle.gramCertificate);
  return {
    complete: true,
    environment: 'source-independent JavaScript audit',
    searchSnapshot: bundle.searchSnapshot,
    cases: bundle.cases.length,
    nodes: summaries.reduce((total, row) => total + row.nodes, 0),
    rawWords: 1,
    exactGramRejections: 1,
    remainingWords: 0,
    frontier: 0,
    summaries,
    gram,
    leanStatus: 'pending native checking and full geometric assembly'
  };
}

module.exports = { audit };
if (require.main === module) {
  const fs = require('node:fs');
  const bundle = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
  console.log(JSON.stringify(audit(bundle), null, 2));
}
