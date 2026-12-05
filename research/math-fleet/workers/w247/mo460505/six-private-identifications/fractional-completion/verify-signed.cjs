'use strict';

const fs = require('node:fs');
const path = require('node:path');
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
const base = read('../witness.json');
const terms = read('signed-index-one.json');
const key = row => row.slice().sort((a,b)=>a-b).join(',');
const pairs = row => row.flatMap((b,i)=>row.slice(0,i).map(a=>key([a,b])));
const pairCounts = new Map();
const used = new Set();
const fixed = new Set(base.rootBlocks.flatMap(pairs));
const projectedLines = base.signedSections.flatMap(S=>base.template.map(r=>r.map(i=>Math.abs(S[i]))));
function include(row,coefficient,prescribed) {
  if (row.length!==6 || new Set(row).size!==6 || !row.every(d=>Number.isInteger(d)&&d>=1&&d<=66))throw Error('invalid block');
  if (!Number.isSafeInteger(coefficient) || !coefficient || used.has(key(row)))throw Error('invalid coefficient or duplicate block');
  used.add(key(row));
  if (!prescribed && pairs(row).some(p=>fixed.has(p)))throw Error('reused fixed pair');
  for (const L of projectedLines) {
    const size=L.filter(a=>row.includes(a)).length;
    if(size===2)throw Error('split projected section line');
  }
  for (const p of pairs(row))pairCounts.set(p,(pairCounts.get(p)||0)+coefficient);
}
for (const B of base.rootBlocks)include(B,1,true);
for (const [B,c] of terms)include(B,c,false);
for(let b=2;b<=66;b++)for(let a=1;a<b;a++)if(pairCounts.get(key([a,b]))!==1)throw Error('pair incidence mismatch');
const coeff=terms.map(t=>t[1]);
console.log(JSON.stringify({targetIndex:1,prescribedBlocks:base.rootBlocks.length,additionalNonzeroCoefficients:terms.length,positiveAdditionalCoefficients:coeff.filter(n=>n>0).length,negativeAdditionalCoefficients:coeff.filter(n=>n<0).length,minimumCoefficient:Math.min(...coeff),maximumCoefficient:Math.max(...coeff),additionalTotalWeight:coeff.reduce((s,n)=>s+n,0),additionalAbsoluteWeight:coeff.reduce((s,n)=>s+Math.abs(n),0),exactPairEquations:pairCounts.size},null,2));
