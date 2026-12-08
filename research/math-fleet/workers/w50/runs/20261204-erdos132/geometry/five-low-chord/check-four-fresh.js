'use strict';
const assert=require('node:assert/strict');
const {lowChordLiftModel}=require('./lifted-words.js'),{lowChordExactHost}=require('./rank-two-seeds.js'),{lowChordPolynomials}=require('./host-polynomials.js'),{fourFreshCharts}=require('./four-fresh-charts.js'),{fourFreshBank,fourFreshCritical,fourFreshMax}=require('./four-fresh-generic.js'),{hostResidueChart}=require('./residue-supports.js'),{fourFreshSupports,evalFourFreshSupports}=require('./four-fresh-fibers.js'),{fourFreshGlobal,infinityFourFresh,fixedFourFresh}=require('./four-fresh-global.js'),{resolveFourFresh}=require('./four-fresh-exceptional.js');
// Bind the same noncentrality lemma used by the zero-spare word census.
const {noncentralWord}=require('./rank-one-groups.js');
const {fourFreshWords}=require('./four-fresh-words.js');
const [o,g,i]=process.argv.slice(2).map(Number),K=lowChordExactHost(o,g),P=lowChordPolynomials(K),M=lowChordLiftModel(o,g),chart=fourFreshCharts(o,g,K,P)[i];
if(!chart)throw Error('unknown pencil');
const r=fourFreshWords(K,P,M,chart,noncentralWord),data={K,P,M,chart,r},S=fourFreshSupports(data,fourFreshBank,fourFreshCritical,fourFreshMax);
const a=evalFourFreshSupports(data,S,o,g,lowChordLiftModel,hostResidueChart,fourFreshMax);
const v={index:i,name:chart.name,stats:r.stats,generic:S.generic,positions:S.positions,tests:S.tests,...a};
assert.deepEqual(v,require('./four-fresh/'+o+'-'+g+'-'+i+'.json'));
const inf=require('./four-fresh-infinity.json').find(x=>x.o===o&&x.g===g).r[i];
assert.deepEqual({chart:chart.name,...infinityFourFresh(data,fourFreshGlobal)},inf);
assert.ok(!inf.bad?.length);
if(a.open.length){
 const ex=resolveFourFresh(data,S,a.open,lowChordLiftModel,hostResidueChart,fourFreshMax,fixedFourFresh,fourFreshGlobal,evalFourFreshSupports,o,g);
 assert.deepEqual(ex,require('./four-fresh-exceptional/'+o+'-'+g+'-'+i+'.json'));
 for(const x of ex){assert.ok(!x.residual?.open.length);for(const c of x.cases){assert.ok(!c.bad?.length);if(c.maximum>=17)assert.ok(c.maximum<=19&&Object.values(c.minRare).every(n=>n>=4)&&Object.values(c.second).every(n=>n<=9));}}
}
console.log(JSON.stringify({host:o,gap:g,chart:i,generic:S.generic,supports:S.supports.length,exactExceptions:a.open.length}));
