'use strict';

const fs = require('node:fs');
const { fourSeedPencil } = require('./four-seed-pencil.js');
const { modelThreeMasks, concurrentMasks, finiteFieldOfSteps } = require('../six-higher-model-three-number-field.js');

function gradeFourPhase(B, support) {
  const rectangles = new WeakMap();
  const rect = poly => {
    if (!rectangles.has(poly)) rectangles.set(poly, B.K.rect(poly));
    return rectangles.get(poly);
  };
  const K = { ...B.K, D: [], rect };
  const coefficients = support.phasePolynomial.map(BigInt);
  const degree = coefficients.length - 1;
  const lead = coefficients[degree];
  const minpoly = coefficients.map((c, i) => i === degree ? 1n : c * lead ** BigInt(degree - 1 - i));
  const numberField = finiteFieldOfSteps(minpoly, lead);
  const first = B.build(support.ids[0]);
  const shared = first.guards.slice(0, 1 + B.n + B.n * (B.n - 1) / 2);
  if (shared.some(g => !numberField.cast(rect(g)).length)) {
    return { phasePolynomial: support.phasePolynomial, recordCount: support.ids.length,
      scale: lead.toString(), fields: 1, eligible: [] };
  }
  const kernel = {
    K, records: B.records.map((_, i) => ({ word: i })),
    build(i) {
      const z = B.build(i);
      return { r: z.norm, off: K.one, central: K.one, forbidden: z.guards, options: B.forced ? [...z.groups, [B.forced]] : z.groups };
    },
  };
  const masks = [];
  let field, scale;
  for (let i = 0; i < support.ids.length; i += 20) {
    const ids = support.ids.slice(i, i + 20);
    const part = modelThreeMasks(kernel, { poly: support.phasePolynomial, recordIds: ids }, 'phase');
    // FLINT passed a primitive irreducible rational phase factor.
    if (part.pieces.length !== 1) throw Error('expected one irreducible phase field');
    const piece = part.pieces[0];
    if (field && field.join() !== piece.f.join()) throw Error('phase changed across batches');
    field = piece.f;
    scale = part.scale;
    masks.push(...piece.masks);
  }
  const q = concurrentMasks({ scale, pieces: [{ f: field, masks }] }, 10);
  return {
    phasePolynomial: support.phasePolynomial, recordCount: support.ids.length,
    scale: q.scale, fields: q.pieces.length, eligible: q.pieces.filter(p => p.wild.length >= 10 || p.atoms.length),
  };
}

module.exports = { gradeFourPhase };
if (require.main === module) {
  const data = JSON.parse(fs.readFileSync(process.argv[2]));
  const B = fourSeedPencil(require('./cover-4.json').terminal[1], data.chart, false, data.merge || null);
  const first = Number(process.argv[3] || 0);
  const end = process.argv[4] ? Number(process.argv[4]) : data.supports.length;
  const results = data.supports.slice(first, end).map(s => gradeFourPhase(B, s));
  console.log(JSON.stringify({ chart: data.chart, ...(data.merge ? { merge: data.merge } : {}), first, end, results }));
}


