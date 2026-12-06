'use strict';
const fs = require('node:fs');
const path = require('node:path');
const { structural } = require('./verify-five-structure.cjs');
const { spectrumProof } = require('./verify-five-spectrum.cjs');
const { atoms, rectShapes, rectProof } = require('./verify-velocity-rectangles.cjs');

function residualSpectra() {
  const shapes = new Map(), residual = [];
  for (let a = 2; a <= 4; a++) {
    for (const v of structural(a, a).spectra) {
      const ab = atoms(v);
      if (ab.length !== 2) continue;
      const s = rectShapes(v, ab, Math.min(17, ab[1] - 1));
      const key = JSON.stringify(s);
      if (!shapes.has(key)) shapes.set(key, rectProof(s.axis, s.trans, s.N, 128).closed);
      if (!shapes.get(key) && ab[1] < 17) residual.push(v);
    }
  }
  return residual.sort((a,b) => a[0]-b[0] || a[4]-b[4] || a[3]-b[3] || a[2]-b[2] || a[1]-b[1]);
}
function outputRow(z) {
  const depths = z.runs.map(q => q.ledger.length);
  const nodes = z.runs.map(q => q.ledger.reduce((n,row) => n+row[1], 0));
  const weights = nodes.reduce((n,x,i) => n+(i+1)*x, 0);
  const hinges = depths.reduce((n,x,i) => n+(i+1)*x, 0);
  return [...z.v,z.phases,z.systems,z.maxPrecision,z.maxFrontier,weights,hinges].join(',');
}
function verify(first=0, step=1) {
  const rows = fs.readFileSync(path.join(__dirname,'five-two-atom-spectra.csv'),'utf8').trimEnd().split('\n').slice(1);
  const v = residualSpectra();
  if (rows.length !== 1055 || v.length !== rows.length) throw Error('residual spectrum count');
  let spectra=0, phases=0, systems=0, maxPrecision=0, maxFrontier=0;
  for (let i=first; i<v.length; i+=step) {
    const z = spectrumProof(v[i]);
    if (outputRow(z)!==rows[i]) throw Error('spectrum certificate differs at '+v[i]);
    spectra++; phases+=z.phases; systems+=z.systems;
    maxPrecision=Math.max(maxPrecision,z.maxPrecision); maxFrontier=Math.max(maxFrontier,z.maxFrontier);
  }
  return {spectra, phases, systems, maxPrecision, maxFrontier};
}
if(require.main===module) {
  const first=Number(process.argv[2]||0), step=Number(process.argv[3]||1);
  if(!Number.isSafeInteger(first)||!Number.isSafeInteger(step)||first<0||step<1||first>=step)throw Error('expected shard index and count');
  console.log(JSON.stringify(verify(first,step),null,2));
}
module.exports = { residualSpectra, outputRow, verify };
