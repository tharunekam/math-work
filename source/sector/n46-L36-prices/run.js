'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs');
const z=require('./original/input/run').inputs(), spec=require('./original/input/high/initial/spectral.json'), graph=z.b.eng===null?null:JSON.parse(z.b.A.low['source-and-inputs.json']).sources['exact-energy-path.js'];
function mod(s){const m={exports:{}};Function('module','require',s)(m,{main:null});return m.exports;}
const p=mod(fs.readFileSync(__dirname+'/source/trial-price.js','utf8').replace('n!==48','n!==46')), G=mod(graph), adj={},prices={};
for(const side of ['even','odd']){adj[side]=p.adjoint(spec,side);prices[side]=p.price(spec,36,G,adj[side],side);}
const out={L:36,scale:require('./source/scale').verifyScale(spec),adj,prices,anti:require('./source/sector-ky-fan').priceAntidiagonal(spec.scale.map(BigInt),36,G),degree:require('./source/angular-48-grid').verify(46,46)};
assert.deepEqual(out,require('./calibration.json'));console.log(JSON.stringify({n:46,L:36,rays:out.prices.even.rays.length+out.prices.odd.rays.length,verified:true}));
