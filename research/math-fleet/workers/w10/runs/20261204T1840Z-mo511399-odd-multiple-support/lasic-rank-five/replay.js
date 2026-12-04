"use strict";
const assert=require("node:assert/strict");
const {ratios,chooseScales,cubicPool,arbitraryOrigins,smallModels,lokal,chartLattice}=require("./construction.js");
const expected=require("./results.json"),deep=require("./lattice-charts.json");
const R=ratios(expected.ratioBound);
assert.equal(R.tested,expected.rawPrimitiveTrials);
const selected=chooseScales(R.out,expected.selected);
assert.deepEqual([R.out.length,selected.attempts,selected.distinct],[expected.primitiveRatios,expected.scaleCount,expected.gapClasses]);
const totals={},hist={},all=[];
for(const z of selected.chosen){
 const curve=cubicPool(z.r,z.pn,z.qn);
 const check=arbitraryOrigins(curve);
 for(const k of Object.keys(expected.broad))totals[k]=(totals[k]||0)+check.stats[k];
 const rank=lokal(curve).rankLower;
 hist[rank]=(hist[rank]||0)+1;
 for(const model of smallModels(curve))all.push({...model,r:z.r,p:z.pn,q:z.qn,rank});
}
assert.deepEqual(totals,expected.broad);
assert.deepEqual(hist,expected.rankLowerHistogram);
assert.equal(all.length,expected.lowPositiveOriginModels);
assert.equal(all.filter(x=>x.rank===5).length,expected.rankFiveLowModels);
let words=0,checks=0,models=0;
for(const g of deep){
 const census=all.filter(x=>String(x.r)===String(g.r)&&x.p===g.pn&&x.q===g.qn);
 const ms=g.abc.map(c=>census.find(z=>String(z.abc)===String(c)));
 assert(ms.every(Boolean));
 const run=chartLattice(g.r,g.pn,g.qn,ms,expected.deep.L1);
 words+=run.words;checks+=run.checks;models+=ms.length;
 for(const m of run.models)assert.deepEqual(m.known,m.inputs);
}
assert.deepEqual([words,checks,models],[expected.deep.words,expected.deep.torsionChecks,expected.deep.models]);
console.log(JSON.stringify({totals,hist,words,checks,models}));
