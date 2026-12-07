'use strict';
const assert=require('node:assert/strict');
const src=require('./source/high/run'),base=require('./source/high/order48').open(src.originals()),inputs=require('./source/production/inputs.json'),G=require('./graph').instantiate(base,{...src.originals(),fastBlock:require("node:fs").readFileSync(__dirname+"/fast-block.js","utf8")},inputs,38);
if(process.argv.includes('--full-inputs'))assert.deepEqual(base.inputs(),inputs);
const scalar=G.scalar();assert.deepEqual(scalar,require('./scalar.json'));
const planes=G.standard([[],[1,3],[1,4],[1,5],[1,6],[2,4],[2,5],[3,5]]);assert.deepEqual(planes,require('./planes.json'));
const extra=G.cachedBank(require('./anchors.json'));assert.deepEqual(extra,require('./extra-planes.json'));const out=G.search(scalar,[...planes,...extra],80000);assert.deepEqual(out,require('./terminal.json'));
const c=G.close(out.words);assert.deepEqual(c,require('./closure.json'));assert.ok(c.covered&&BigInt(c.minimum)>0n);
console.log(JSON.stringify({n:48,L:38,cells:scalar.cuts.length,planes:planes.length,terminals:out.words.length,minimum:c.minimum,complete:true}));
