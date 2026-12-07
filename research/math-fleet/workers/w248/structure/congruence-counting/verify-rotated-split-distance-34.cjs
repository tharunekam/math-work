'use strict';
const {rotatedCandidates}=require('./stream-rotated-split-candidates.cjs');
const {level}=require('./euclidean-translation-certificates.cjs');
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
const {solve}=require('./verify-opposite-cusp-50-signed-buckets.cjs');
const candidates=require('./rotated-split-candidates-33.json'),ledger=require('./rotated-split-33-euclidean-ledger.json');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 if(replay&&!eq(rotatedCandidates(33,1341),candidates))throw Error('primitive rows');
 if(candidates.rowCount!==11405774||candidates.H!==16897||candidates.matrices!==1127152||candidates.byLevel.length!==5155)throw Error('arithmetic census');
 const qs=[];let counts=[0,0,0,0];for(let i=0;i<candidates.byLevel.length;i++){const [n,ks]=candidates.byLevel[i],a=ledger.rows[i];
  if(n!==a.n||ks.length!==a.candidates||a.candidates!==a.volume+a.short+a.equal+a.difficult.length)throw Error('candidate coverage');
  if(replay){const test=ks.filter(k=>!smallK(n,k).diameterTooLarge),t=level(n,test);if(!eq({n,candidates:ks.length,volume:ks.length-test.length,...t},a))throw Error('word replay');}
  counts=counts.map((v,j)=>v+[a.candidates,a.short,a.equal,a.volume][j]);
  if(a.difficult.length)qs.push({n,ks:a.difficult,L:Math.max(...a.difficult)+2});
 }
 if(!eq(counts,[163356,163037,316,0])||!eq(qs,[{n:1344,ks:[41,43],L:45},{n:1566,ks:[47],L:49}]))throw Error('residual');
 const r=solve(qs,'separate');if(r.details.some(z=>z.rows.some(v=>!['signed-diameter','mixed'].includes(v[1]))))throw Error('remaining rotation');
 return r;
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));
module.exports={verify};
