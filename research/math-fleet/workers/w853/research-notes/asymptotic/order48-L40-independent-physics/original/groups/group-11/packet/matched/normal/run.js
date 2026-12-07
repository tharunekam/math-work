'use strict';
const fs=require('node:fs'),p=require('node:path'),assert=require('node:assert/strict');
const read=k=>fs.readFileSync(p.join(__dirname,k),'utf8');
const get=k=>JSON.parse(read(k));
const mod=s=>{const m={exports:{}};new Function('module','require',s)(m,{main:null});return m.exports;};
const raw=require('./core/high/run').originals(),base=require('./core/high/order48').open(raw),inputs=get('core/production/inputs.json');
if(process.argv.includes('--full-inputs'))assert.deepEqual(base.inputs(),inputs);
const F=require('./model'),K=require('./sector-ky-fan'),natural=get('core/high/initial/spectral.json'),c=natural.scale.map(BigInt),graph=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js']);
const files={};for(const f of ['angular/curve.js','angular/tighten.js','angular/moremarks.js','baseline-source.js','cover-model.js','physical-grid.js','site-moments.js','site-bounds.js','reflected-boxes.js'])files[f]=read('upstream/'+f);
files['sector-ky-fan.js']=read('sector-ky-fan.js'); files['angular-48-grid.js']=read('angular-48-grid.js');
const scope=get('scope.json'),{L}=scope;
const actualAnti=K.priceAntidiagonal(c,L,graph),prices=mod(F.adaptGrid(files['physical-grid.js'])),table=[];
for(const [lo,hi] of scope.globalGrids)table.push(prices.priceGrid(48,L,lo,hi,c,graph).values);
if(scope.localGrids.length){const calc=mod(F.adaptGrid(files['site-moments.js'])),site=mod(F.adaptSites(files['site-bounds.js'])),ref=mod(F.adaptSites(files['reflected-boxes.js']));
  for(const {D,grids} of scope.localGrids){const intervals=ref.reflectedBoxes(c,L,graph,D,site.sites(c,L,graph,D));for(const [lo,hi] of grids)table.push({...calc.priceGrid(48,L,lo,hi,c,graph,intervals).values,scaleDelta:D});}
}
files['raw-conditioned-site-prices.js']=read('raw-conditioned-site-prices.js');
const cond=mod(F.adaptGrid(files['raw-conditioned-site-prices.js'])).priceGrid;const cs=mod(F.adaptSites(files['site-bounds.js'])).sites,rf=mod(F.adaptSites(files['reflected-boxes.js'])).reflectedBoxes;
for(const {D,lo,hi}of scope.conditioned){const fold=rf(c,L,graph,D,cs(c,L,graph,D));table.push(...cond(48,L,lo,hi,c,graph,scope.thresholds.map(v=>[0,v]),fold).values.map(w=>({...w,cap:w.right,scaleDelta:D})));}

require('./scale').verifyScale(natural);const P=require('./trial-price'),X=get('adjoints.json'),spec={};for(const side of ['even','odd'])spec[side]=P.price(natural,L,graph,X[side],side);
 assert.deepEqual(spec,get('trial-prices.json'));assert.deepEqual(table,get('row-tables.json'));
 files['signed-rayleigh.js']=read('signed-rayleigh.js');files['two-eigenvalues.js']=read('two-eigenvalues.js');files['trial-prices.json']=JSON.stringify(spec);
 const M=F.build(files,raw,base,inputs,L,table,K,actualAnti,natural,true),expected=get('ledger.json'),out=[];
function refinedCells(M,g,scope){
 const strict=v=>BigInt(v)*100000n>1193386972819n, thresholds=scope.thresholds;
 if(!thresholds.length||thresholds.some((v,i)=>!Number.isSafeInteger(v)||v<=0||i&&v<=thresholds[i-1]))throw Error('raw gradient cuts');
 function price(row){globalThis.rawLimit48=null;const c=M.eval(row);if(c[4])return c;
  const branch=[];let from=row[2];for(const cap of [...thresholds.filter(u=>u>from),null]){globalThis.rawLimit48=cap;const score=M.eval([row[0],row[1],from,row[3]]);branch.push({from,cap,score:score[2]});from=cap;}globalThis.rawLimit48=null;
  if(from!==null||branch[0].from!==row[2]||branch.some((r,i)=>i>0&&r.from!==branch[i-1].cap||r.cap!==null&&r.cap<=r.from))throw Error('raw interval gap');
  const v=Math.max(c[2],Math.min(...branch.map(x=>x.score)));return [row[0],row[1],v,'raw-gradient',strict(v),{base:c[2],branches:branch}];
 }
 const coarse=price(g.row);if(coarse[4]||scope.coarseOnly)return {coarse,cells:[coarse]};const maxDepth=scope.maxDepth||0;
 function refine(row,depth){const c=price(row);if(c[4]||depth>=maxDepth||row[1]-row[0]<2)return [c];const mid=Math.floor((row[0]+row[1])/2);return [...refine([row[0],mid,...row.slice(2)],depth+1),...refine([mid,row[1],...row.slice(2)],depth+1)];}
 return {coarse,cells:g.cuts.flatMap(r=>refine(r,0))};
}
let cursor=0,lower=Infinity,failed=0,passed=0;
for(const [i,g] of M.entries.entries()){
  const {coarse,cells}=refinedCells(M,g,scope),result={i,coarse,cells};
  assert.deepEqual(result,expected[i]);out.push(result);
  for(const [a,b,v,,ok]of cells){assert.ok(cursor===a&&b>a);assert.equal(ok,BigInt(v)*100000n>1193386972819n);if(ok){passed++;lower=Math.min(lower,v);}else failed++;cursor=b;}
}
assert.equal(cursor,682089);assert.equal(out.length,expected.length);
if(scope.claimedWhole)assert.equal(failed,0);
console.log(JSON.stringify({n:48,L,passed,failed,minimumPassing:lower,closed:failed===0,varianceEndpoint:cursor}));
