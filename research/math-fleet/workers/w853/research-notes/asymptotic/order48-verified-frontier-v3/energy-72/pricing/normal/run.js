'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
const get=k=>JSON.parse(read(k));
const mod=s=>{const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;};
const raw=require('./core/high/run').originals(),base=require('./core/high/order48').open(raw),inputs=get('core/production/inputs.json');
if(process.argv.includes('--full-inputs'))assert.deepEqual(base.inputs(),inputs);
const F=require('./model'),K=require('./sector-ky-fan'),natural=get('core/high/initial/spectral.json'),c=natural.scale.map(BigInt),graph=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']);
const files={};for(const f of ['angular/curve.js','angular/tighten.js','angular/moremarks.js','baseline-source.js','cover-model.js','physical-grid.js','site-moments.js','site-bounds.js','reflected-boxes.js'])files[f]=read('upstream/'+f);
files['sector-ky-fan.js']=read('sector-ky-fan.js');
const scope=get('scope.json'),{L}=scope;
const actualAnti=K.priceAntidiagonal(c,L,graph),prices=mod(F.adaptGrid(files['physical-grid.js'])),table=[];
for(const [lo,hi] of scope.globalGrids)table.push(prices.priceGrid(48,L,lo,hi,c,graph).values);
if(scope.localGrids.length){const calc=mod(F.adaptGrid(files['site-moments.js'])),site=mod(F.adaptSites(files['site-bounds.js'])),ref=mod(F.adaptSites(files['reflected-boxes.js']));
  for(const {D,grids} of scope.localGrids){const intervals=ref.reflectedBoxes(c,L,graph,D,site.sites(c,L,graph,D));for(const [lo,hi] of grids)table.push({...calc.priceGrid(48,L,lo,hi,c,graph,intervals).values,scaleDelta:D});}
}
const M=F.build(files,raw,base,inputs,L,table,K,actualAnti,natural,true),expected=get('ledger.json'),out=[];
let cursor=0,lower=Infinity,failed=0,passed=0;
for(const [i,g] of M.entries.entries()){
  const coarse=M.eval(g.row),cells=coarse[4]?[coarse]:g.cuts.map(c=>M.eval(c)),result={i,coarse,cells};
  assert.deepEqual(result,expected[i]);out.push(result);
  for(const [a,b,v,,ok]of cells){assert.ok(cursor===a&&b>a);assert.equal(ok,BigInt(v)*100000n>1193386972819n);if(ok){passed++;lower=Math.min(lower,v);}else failed++;cursor=b;}
}
assert.equal(cursor,682089);assert.equal(out.length,expected.length);
if(scope.claimedWhole)assert.equal(failed,0);
console.log(JSON.stringify({n:48,L,passed,failed,minimumPassing:lower,closed:failed===0,varianceEndpoint:cursor}));
