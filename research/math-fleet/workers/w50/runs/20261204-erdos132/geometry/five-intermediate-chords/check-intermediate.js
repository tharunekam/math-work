'use strict';
const assert=require('node:assert/strict');
const {directFive}=require('../five-circular-high-direct-tori.js'),{jointSix}=require('../verify_six_joint_coordinates.js'),{integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js');
const {cyclicPinField}=require('./cyclic-field.js'),{finiteHostBank}=require('./finite-bank.js'),{intermediateCharts,intermediateResidue}=require('./four-chord-seeds.js'),{exhaustedWords,exhaustedSupports}=require('./exhausted-curve.js');
const {lowChordBank}=require('../five-low-chord/low-bank.js'),{lowChordIntervalGraph,lowBankSubsetGrades}=require('../five-low-chord/low-bank-graph.js'),{gradeLowSeed}=require('../five-low-chord/low-seed-grade.js'),{lowChordPolynomials}=require('../five-low-chord/host-polynomials.js'),{fourFreshWords}=require('../five-low-chord/four-fresh-words.js'),{noncentralWord}=require('../five-low-chord/rank-one-groups.js');
const {fourFreshBank,fourFreshCritical,fourFreshMax}=require('../five-low-chord/four-fresh-generic.js'),{hostResidueChart}=require('../five-low-chord/residue-supports.js'),{fourFreshSupports,evalFourFreshSupports}=require('../five-low-chord/four-fresh-fibers.js'),{fourFreshGlobal,infinityFourFresh,fixedFourFresh}=require('../five-low-chord/four-fresh-global.js'),{resolveFourFresh}=require('../five-low-chord/four-fresh-exceptional.js');
const k=Number(process.argv[2]),mode=process.argv[3],i=Number(process.argv[4]),cover=require('./cover-'+k+'.json');
if(mode==='cover'){assert.deepEqual(directFive(k),cover);console.log(k,cover.canonicalStates,cover.terminal.length);}
else if(mode==='moving'){
 const q=cover.terminal[i];if(k!==6||q.d!==1||q.H.length!==6)throw Error('unknown moving chart');
 const m=Math.min(...q.P.map(p=>p[0])),chart={h:q.h,classes:6,sites:q.P.map(([k,j])=>[k-m,j])};
 console.log(JSON.stringify({i,chart,...jointSix(chart,5)},null,2));
}else{
 const shape=cover.terminal.filter(v=>!v.d&&v.H.length===k)[i];if(!shape)throw Error('unknown rigid shape');
 if(mode==='calibrated'){
  const q=finiteHostBank(shape,k,cyclicPinField,lowChordBank,integerPolynomials,realAlgebraicBoxes,lowChordIntervalGraph,gradeLowSeed,lowBankSubsetGrades);
  assert.deepEqual(q,require('./finite-'+k+'/'+i+'.json'));assert.equal(q.bad.length,0);if(k>=5)assert.ok(q.max+4*q.eligibleAxes<17);console.log(k,i,q.max,q.eligibleAxes);
 }else if(k===4&&mode==='curves'){
  const o=shape.h,idx=shape.P.map(q=>q[0]),K=cyclicPinField(o,idx),P=lowChordPolynomials(K),charts=intermediateCharts(shape,K,P);
  const mod=(o,_,p)=>intermediateResidue(o,idx,p),M=mod(o,0,o===10?2521:1009);
  for(let j=0;j<charts.length;j+=4){
   const rows=[];for(let l=j;l<Math.min(charts.length,j+4);l++){const chart=charts[l],n=chart.L.length;
    const r=n===8?exhaustedWords(K,P,chart):fourFreshWords(K,P,M,chart,noncentralWord),data={K,P,M,chart,r};
    const S=n===8?exhaustedSupports(data,fourFreshBank,fourFreshMax):fourFreshSupports(data,fourFreshBank,fourFreshCritical,fourFreshMax);
    const a=evalFourFreshSupports(data,S,o,0,mod,hostResidueChart,fourFreshMax),ex=resolveFourFresh(data,S,a.open,mod,hostResidueChart,fourFreshMax,fixedFourFresh,fourFreshGlobal,evalFourFreshSupports,o,0),inf=infinityFourFresh(data,fourFreshGlobal);
    rows.push({chart:l,name:chart.name,hues:n,stats:r.stats,generic:S.generic,positions:S.positions,tests:S.tests,...a,infinity:inf,exceptions:ex});assert.ok(!a.open.length&&!inf.bad?.length&&(inf.maximum??0)<17);
   }assert.deepEqual(rows,require('./four-fibers/'+i+'-'+j+'.json'));
  }console.log(k,i,charts.length);
 }else throw Error('unknown mode');
}
