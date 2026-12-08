'use strict';
const assert=require('node:assert/strict');
const {lowChordLiftModel,lowChordLiftWords}=require('./lifted-words.js');
const {probeLowChordPlanes}=require('./plane-probes.js');
const {lowChordProbeClique}=require('./probe-clique.js');
const {lowChordExactHost,rankTwoSeed}=require('./rank-two-seeds.js');
const {finiteLowChordTransfer,rankTwoSlice}=require('./rank-two-grades.js');
const {exactRankOneGroups}=require('./rank-one-groups.js');
const {jointLowChordPlanes}=require('./joint-planes.js');
const {lowChordPolynomials}=require('./host-polynomials.js');
const {parameterLowChordPlane}=require('./single-plane-chart.js');
const {gradeSingleLowChord}=require('./single-plane-grade.js');
const {exceptionalHexagonalSeeds}=require('./exceptional-hexagon.js');
const [o,g]=process.argv.slice(2,4).map(Number),run=process.argv[4],start=Number(process.argv[5]);
if(![[6,1],[7,1],[7,2],[7,3]].some(([a,b])=>a===o&&b===g))throw Error('unknown five-pin host');
if(run==='rank-two'){
 assert.ok(Number.isInteger(start)&&start>=0&&start<32768&&start%4096===0);
 const r=rankTwoSlice(o,g,start,start+4096,lowChordExactHost,rankTwoSeed,lowChordLiftModel,lowChordProbeClique);
 assert.deepEqual(r,require('./rank-two/'+o+'-'+g+'-'+start+'.json'));assert.equal(r.open.length,0);console.log(JSON.stringify(r));
}else{
 const K=lowChordExactHost(o,g),M=lowChordLiftModel(o,g),W=lowChordLiftWords(M),p=probeLowChordPlanes(M,W),groups=exactRankOneGroups(K,M,W,p);
 if(run==='joint'){
  assert.ok(Number.isInteger(start)&&start>=0&&start<groups.list.length&&start%32===0);
  const r=jointLowChordPlanes(K,groups,start,Math.min(start+32,groups.list.length),rankTwoSeed,finiteLowChordTransfer(o,g,K,lowChordLiftModel,lowChordProbeClique));
  assert.deepEqual(r,require('./joint-planes/'+o+'-'+g+'-'+start+'.json'));assert.equal(r.open.length,0);console.log(JSON.stringify(r));
 }else if(run==='single'){
  const rr=[];
  for(const [i,v] of groups.list.entries()){
   if(6+new Set(groups.universal.concat(v.words).map(w=>w>>6)).size<17)continue;
   rr.push({i,...gradeSingleLowChord(parameterLowChordPlane(K,v,groups.universal,lowChordPolynomials))});
  }
  assert.deepEqual(rr,require('./one-plane/'+o+'-'+g+'.json'));
  for(const q of rr)if(q.maximum>=17){
   assert.ok(o===6&&[221,240].includes(q.i));assert.deepEqual(q.large,[{support:'3/1',maximum:19}]);
   const c=parameterLowChordPlane(K,groups.list[q.i],groups.universal,lowChordPolynomials);
   const [d,x,y]=c.Q.map(v=>v.reduceRight((a,b)=>a*(-3n)+b[0],0n));
   assert.ok(d!==0n&&x===-3n*d&&(3n*y)**2n===d*d);
  }
  const x=exceptionalHexagonalSeeds();assert.deepEqual(x,require('./exceptional-hexagon.json'));
  assert.ok(x.every(r=>!r.examples.length&&Object.values(r.minRare).every(n=>n>=4)));
  console.log(JSON.stringify({heavy:rr.length,large:rr.filter(q=>q.maximum>=17).length,exceptions:x}));
 }else throw Error('choose rank-two, joint, or single'); 
}
