'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict'),K=require('./sector-ky-fan');
const raw={};for(let i=0;i<6;i++)Object.assign(raw,require('./inputs/initial/stock/part-'+i+'.json'));
const base=require('./inputs/order48').open(raw),sample=require('./inputs/initial/spectral.json'),E=JSON.parse(base.A.low['source-and-inputs.json']);
const graph=require('./inputs/order48').moduleOf(E.sources['exact-energy-path.js']);
const prices=K.priceAntidiagonal(sample.scale.map(BigInt),54,graph),prefixes=K.bottomPrefixes(sample.axes);
assert.deepEqual(prices,require('./energy54-antidiagonal.json'));assert.deepEqual(prefixes,require('./natural-prefixes.json'));
const fee=K.bound(54,[32n,100n],[54n,2304n],[25n,1000000n],[970n,1000n],[1008n,1000n],prices,prefixes);
assert.deepEqual(fee,[288960230n,1000000000n]);console.log(JSON.stringify({n:48,energy:54,negativeTraceNumerator:String(fee[0]),denominator:String(fee[1]),conditionalTestOnly:true}));
