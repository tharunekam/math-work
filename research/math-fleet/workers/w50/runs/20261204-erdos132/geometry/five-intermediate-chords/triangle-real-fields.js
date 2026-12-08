'use strict';

const fs = require('node:fs');
const readline = require('node:readline');
const { modelThreeMasks, concurrentMasks } = require('../six-higher-model-three-number-field.js');

const rect = rows => rows.map(row => row.map(BigInt));
const one = [[1n]];
const K = { rect: p => p, one, D: [] };

async function grade(path) {
  const projection = JSON.parse(fs.readFileSync(path));
  const fields = projection.supports.map(s => ({ source: s, masks: [], seen: new Set(), algebra: null, scale: null }));
  const byId = new Map();
  for (const f of fields) for (const id of f.source.ids) {
    if (!byId.has(id)) byId.set(id, []);
    byId.get(id).push(f);
  }
  for await (const line of readline.createInterface({ input: process.stdin, crlfDelay: Infinity })) {
    const src = JSON.parse(line);
    if (!byId.has(src.id)) throw Error('unexpected observer');
    const row = { r: rect(src.r), off: one, central: one,
      forbidden: src.forbidden.map(rect), options: src.options.map(group => group.map(rect)) };
    const kernel = { K, records: [{ word: 0 }], build: () => row };
    for (const f of byId.get(src.id)) {
      if (f.seen.has(src.id)) throw Error('duplicate observer');
      f.seen.add(src.id);
      const result = modelThreeMasks(kernel, { poly: f.source.phasePolynomial, recordIds: [0] }, 'phase');
      if (result.pieces.length !== 1) throw Error('expected an irreducible phase factor');
      const piece = result.pieces[0];
      if (f.algebra && f.algebra.join() !== piece.f.join()) throw Error('inconsistent phase algebra');
      f.algebra = piece.f;
      f.scale = result.scale;
      for (const mask of piece.masks) f.masks.push({ ...mask, id: src.id });
    }
  }
  const results = fields.map(f => {
    if (f.seen.size !== f.source.ids.length) throw Error('missing observer');
    const q = concurrentMasks({ scale: f.scale, pieces: [{ f: f.algebra, masks: f.masks }] }, 10);
    return { phasePolynomial: f.source.phasePolynomial, recordCount: f.seen.size, scale: q.scale,
      fields: q.pieces.length, eligible: q.pieces.filter(p => p.wild.length >= 10 || p.atoms.length) };
  });
  return { chart: projection.chart, words: projection.words, results };
}

if (require.main === module) {
  grade(process.argv[2]).then(r => console.log(JSON.stringify(r))).catch(e => {
    console.error(e);
    process.exitCode = 1;
  });
}
