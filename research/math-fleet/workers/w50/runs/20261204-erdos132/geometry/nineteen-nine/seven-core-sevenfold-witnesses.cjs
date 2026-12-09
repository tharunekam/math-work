'use strict';
const {host}=require('./seven-core-seven-fibers.cjs');
const {tenWitness}=require('./seven-core-ten-witnesses.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function replay(patterns,receipts){
 const out={templates:0,fields:0,triples:0,passed:0,words:[]},words=new Set();
 for(const r of receipts){const gs=(r.grades||[]).filter(g=>g.atTarget);if(!gs.length)continue;out.templates++;
  const p=patterns[r.i],h=host(p);if(!h.spec)throw Error('previously graded finite spectrum missing');
  for(const g of gs){out.fields++;const rec=reducePalette(g.f,h.spec.polys),c=candidates(p,rec,g.p,7);if(c.p!==g.p||c.z!==g.z)throw Error('certified reduction changed');
   c.nonpins=c.nonpins.filter(x=>x.fresh.length>=7-rec.lengths.length);const w=tenWitness(c,7,true);if(w.triples!==g.eightSubsetTest.triples)throw Error('previous exhaustive triple count changed');
   out.triples+=w.triples;out.passed+=w.passed;for(const row of w.words)words.add(canonicalMetric(Array.from(row,Number),10));
  }
 }out.words=[...words].sort();return out;
}
module.exports={replay};
