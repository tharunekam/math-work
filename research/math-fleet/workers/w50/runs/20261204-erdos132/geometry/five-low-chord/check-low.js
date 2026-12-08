'use strict';
const assert=require('node:assert/strict');
const {integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js');
const {lowChordExactHost}=require('./rank-two-seeds.js'),{lowChordBank}=require('./low-bank.js');
const {realQuadraticExtension,bankSeedModel,seedLowPositions}=require('./low-seed-positions.js');
const {lowChordIntervalGraph,lowBankSubsetGrades}=require('./low-bank-graph.js'),{gradeLowSeed}=require('./low-seed-grade.js');
const {lowRadiusTriples}=require('./low-radius-triples.js'),{radialTripleExceptional}=require('./radial-triple-exceptional.js'),{lowSharedRadii}=require('./low-shared-radii.js'),{thirteenLowSites}=require('./thirteen-low-sites.js');
const {fourFreshGlobal,fixedFourFresh}=require('./four-fresh-global.js');
const {hexagonalThreeOddRays}=require('./three-odd-rays.js'),{lowChordLiftModel}=require('./lifted-words.js'),{lowChordPolynomials}=require('./host-polynomials.js'),{noncentralWord}=require('./rank-one-groups.js'),{fourFreshWords}=require('./four-fresh-words.js');
const {fourFreshBank,fourFreshCritical,fourFreshMax}=require('./four-fresh-generic.js'),{fourFreshSupports,evalFourFreshSupports}=require('./four-fresh-fibers.js'),{hostResidueChart}=require('./residue-supports.js'),{resolveFourFresh}=require('./four-fresh-exceptional.js');
const [o,g]=process.argv.slice(2,4).map(Number),mode=process.argv[4],K=lowChordExactHost(o,g),B=lowChordBank(o,g,K,integerPolynomials,realAlgebraicBoxes);
function verifySeed(seed){const r=seedLowPositions(B,seed);if(!r.points)return r;
 const q=gradeLowSeed(B,r.points,6,lowChordIntervalGraph);assert.ok(!q.bad.length);return q;}
if(mode==='static'||mode==='triples'||mode==='pairs'){
 let n,step,folder,item;
 if(mode==='static'){const ids=B.sites.map((s,i)=>i>=5&&s.fresh===3?i:-1).filter(i=>i>=0);
  n=ids.length;step=16;folder='static-three';item=j=>({i:ids[j],...verifySeed(bankSeedModel(B,B.sites[ids[j]],realQuadraticExtension))});
 }else if(mode==='triples'){const R=lowRadiusTriples(o,g,B,realQuadraticExtension),e=radialTripleExceptional(B,R,realQuadraticExtension);
  assert.deepEqual(e.out,require('./marked-radius/'+o+'-'+g+'-cover.json'));
  assert.ok(e.out.every(v=>v.ordinary>8||(o===6&&v.ids.every(j=>j%2===1))));
  n=e.cache.length;step=8;folder='marked-radius';item=j=>({seed:j,...verifySeed(e.seed(j))});
 }else{const q=lowSharedRadii(B);n=q.seeds.length;step=12;folder='shared-radius';item=j=>({i:j,...verifySeed(q.model(j))});}
 for(let j=0;j<n;j+=step){const rows=Array.from({length:Math.min(step,n-j)},(_,s)=>item(j+s));assert.deepEqual(rows,require('./'+folder+'/'+o+'-'+g+'-'+j+'.json'));}
 console.log(JSON.stringify({o,g,mode,rows:n}));
}else if(mode==='bank'){
 const points=B.sites.filter((s,i)=>i<5||s.fresh<=2).map(q=>q.iv),full=lowBankSubsetGrades(lowChordIntervalGraph(B,points,5));
 const {maxByPalette,...stats}=full;assert.deepEqual({o,g,sites:points.length,...stats},require('./two-fresh-bank.json').find(q=>q.o===o&&q.g===g));
 const q=gradeLowSeed(B,points,5,lowChordIntervalGraph);assert.deepEqual({o,g,...q},require('./two-fresh-rarity.json').find(q=>q.o===o&&q.g===g));assert.ok(!q.bad.length);
 if(o===6){const z=thirteenLowSites(B,lowChordIntervalGraph,fourFreshGlobal);assert.deepEqual(z,require('./thirteen-low-sites.json'));assert.ok(z.results.every(r=>!r.bad.length));}
 else assert.ok(stats.max<13);
 console.log(JSON.stringify({o,g,mode,max:stats.max,subsets:stats.total}));
}else if(mode==='odd'&&o===6){
 const M=lowChordLiftModel(o,g),P=lowChordPolynomials(K),z=hexagonalThreeOddRays(K,P);
 for(let i=0;i<z.length;i++){const chart=z[i],r=fourFreshWords(K,P,M,chart,noncentralWord),data={K,P,M,chart,r};
  const S=fourFreshSupports(data,fourFreshBank,fourFreshCritical,fourFreshMax),q=evalFourFreshSupports(data,S,o,g,lowChordLiftModel,hostResidueChart,fourFreshMax);
  const ex=resolveFourFresh(data,S,q.open,lowChordLiftModel,hostResidueChart,fourFreshMax,fixedFourFresh,fourFreshGlobal,evalFourFreshSupports,o,g);
  assert.deepEqual({name:chart.name,generic:S.generic,...q,exceptions:ex},require('./three-odd-rays/'+i+'.json'));
  assert.ok(ex.every(s=>!s.residual?.open.length&&s.cases.every(c=>!c.bad?.length)));}
 console.log(JSON.stringify({o,g,mode,charts:z.length}));
}else throw Error('choose an applicable low-spoke sector');
