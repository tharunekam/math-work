'use strict';

const {directFive}=require('../five-circular-high-direct-tori.js'),{jointSix}=require('../verify_six_joint_coordinates.js'),{integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js');
const {cyclicPinField}=require('./cyclic-field.js'),{finiteHostBank}=require('./finite-bank.js'),{intermediateCharts,intermediateResidue}=require('./four-chord-seeds.js'),{exhaustedWords,exhaustedSupports}=require('./exhausted-curve.js');
const {lowChordBank}=require('../five-low-chord/low-bank.js'),{lowChordIntervalGraph,lowBankSubsetGrades}=require('../five-low-chord/low-bank-graph.js'),{gradeLowSeed}=require('../five-low-chord/low-seed-grade.js'),{lowChordPolynomials}=require('../five-low-chord/host-polynomials.js'),{fourFreshWords}=require('../five-low-chord/four-fresh-words.js'),{noncentralWord}=require('../five-low-chord/rank-one-groups.js');
const {fourFreshBank,fourFreshCritical,fourFreshMax}=require('../five-low-chord/four-fresh-generic.js'),{hostResidueChart}=require('../five-low-chord/residue-supports.js'),{fourFreshSupports,evalFourFreshSupports}=require('../five-low-chord/four-fresh-fibers.js'),{fourFreshGlobal,infinityFourFresh,fixedFourFresh}=require('../five-low-chord/four-fresh-global.js'),{resolveFourFresh}=require('../five-low-chord/four-fresh-exceptional.js');
const {movingSingularHosts}=require('./moving-singular-hosts.js');
function calibratedSingular(cover,k){return movingSingularHosts(cover,k).map((shape,i)=>({i,charts:shape.charts,...finiteHostBank(shape,k,cyclicPinField,lowChordBank,integerPolynomials,realAlgebraicBoxes,lowChordIntervalGraph,gradeLowSeed,lowBankSubsetGrades)}));}
function fourSingularCurves(shape){
  const o=shape.h,idx=shape.P.map(q=>q[0]),K=cyclicPinField(o,idx),P=lowChordPolynomials(K),charts=intermediateCharts(shape,K,P);
  const mod=(o,_,p)=>intermediateResidue(o,idx,p),M=mod(o,0,o===10?2521:1009);
  const result=[];
  for(let j=0;j<charts.length;j+=4){
   const rows=[];for(let l=j;l<Math.min(charts.length,j+4);l++){const chart=charts[l],n=chart.L.length;
    const r=n===8?exhaustedWords(K,P,chart):fourFreshWords(K,P,M,chart,noncentralWord),data={K,P,M,chart,r};
    const S=n===8?exhaustedSupports(data,fourFreshBank,fourFreshMax):fourFreshSupports(data,fourFreshBank,fourFreshCritical,fourFreshMax);
    const a=evalFourFreshSupports(data,S,o,0,mod,hostResidueChart,fourFreshMax),ex=resolveFourFresh(data,S,a.open,mod,hostResidueChart,fourFreshMax,fixedFourFresh,fourFreshGlobal,evalFourFreshSupports,o,0),inf=infinityFourFresh(data,fourFreshGlobal);
    rows.push({chart:l,name:chart.name,hues:n,stats:r.stats,generic:S.generic,positions:S.positions,tests:S.tests,...a,infinity:inf,exceptions:ex});
   }result.push(...rows);
  }return result;
}
module.exports={calibratedSingular,fourSingularCurves};
if(require.main===module){const assert=require('node:assert/strict'),k=Number(process.argv[2]),cover=require('./cover-'+k+'.json'),i=Number(process.argv[3]);if(k===4){const h=movingSingularHosts(cover,4);assert.deepEqual(fourSingularCurves(h[i]),require('./four-singular/'+i+'.json'));}else{const r=calibratedSingular(cover,k);assert.deepEqual(r,require('./'+(k===5?'five':'six')+'-singular.json'));assert.ok(r.every(v=>v.max+3*v.eligibleAxes<17&&!v.bad.length));}console.log('verified',k,process.argv[3]||'');}
