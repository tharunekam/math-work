'use strict';
const {hybridBonus,qphases}=require('./verify-fifth-speed.cjs');
const receipt=require('./five-wide-check.json');
function replay(){
 const key = v => v.join(',');
 const subset = receipt.unclosed.map(key).sort();
 const neutral = receipt.zeroFixedPrefix.map(x=>key(x.v)).sort();
 if (JSON.stringify(subset)!==JSON.stringify(neutral)) throw Error('fixed-base coverage');
 const spectrumKeys=[...receipt.excludedByFifthVelocity.map(key),
   ...receipt.newWide.map(x=>key(x.v)),...subset];
 if(spectrumKeys.length!==receipt.oldRemaining || new Set(spectrumKeys).size!==receipt.oldRemaining)
   throw Error('five-speed partition');
 const prior=require('node:fs').readFileSync(require('node:path').join(__dirname,'five-smallest-one.csv'),'utf8')
   .trim().split(/\r?\n/).slice(1).map(row=>row.split(',')).filter(c=>c[5]==='remaining')
   .map(c=>c.slice(0,5).join(',')).sort();
 if(JSON.stringify(prior)!==JSON.stringify(spectrumKeys.sort()))throw Error('ancestral spectrum ledger');
 if(receipt.excludedByFifthVelocity.some(v=>v[4]<=19*v[0]))throw Error('fifth-speed input');

 let phases=0,states=0,neutralPhases=0,neutralStates=0,maxBits=0;
 for(const row of receipt.newWide){const {v,D}=row;if(D!==8*v[4])throw Error('physical cutoff');
  const runs=[];for(const p of qphases(v)){const result=hybridBonus(v,D,p,14000,24,true);
   if(!result.closed)throw Error('unclosed '+v+' phase '+p);
   const n=result.ledger.reduce((a,x)=>a+x[1],0);phases++;states+=n;
   runs.push([p,result.ledger.length,n,Math.max(...result.ledger.map(x=>x[1])),result.ledger.at(-1)[3]]);
  }if(JSON.stringify(runs)!==JSON.stringify(row.phases))throw Error('ledger mismatch '+v);
 }
 for(const {v,D,phases: expected} of receipt.zeroFixedPrefix){
  const rows=[];for(const p of qphases(v)){
   const result=hybridBonus(v,D,p,45000,24,true,[0n,0n]);if(!result.closed)throw Error("unclosed zero prefix "+v);
   const n=result.ledger.reduce((a,x)=>a+x[1],0),peak=Math.max(...result.ledger.map(x=>x[1]));
   rows.push([p,result.ledger.length,peak,n,result.ledger.at(-1)[3]]);neutralPhases++;neutralStates+=n;maxBits=Math.max(maxBits,2*result.ledger.length+1);
  }if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error("fixed prefix mismatch "+v);
 }
 if(maxBits!==receipt.fixedPrecision)throw Error("fixed precision mismatch");
 const required=[...receipt.newWide,...receipt.zeroFixedPrefix].filter(row=>row.D>76).map(row=>row.v);
 if(JSON.stringify(required)!==JSON.stringify(receipt.degree76.map(row=>row.v)))throw Error('missing capped spectrum');
 let cappedPhases=0,cappedStates=0;
 for(const {v,D,phases:expected} of receipt.degree76){
  if(D!==76)throw Error('uniform cutoff');const rows=[];
  for(const p of qphases(v)){
   const actual=hybridBonus(v,D,p,45000,15,true,[0n,0n]);if(!actual.closed)throw Error('unclosed capped spectrum');
   const n=actual.ledger.reduce((sum,x)=>sum+x[1],0);
   rows.push([p,actual.ledger.length,Math.max(...actual.ledger.map(x=>x[1])),n,true]);cappedPhases++;cappedStates+=n;
  }
  if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error('capped ledger mismatch');
 }
 return {cappedPhases,cappedStates,spectra:receipt.newWide.length,phases,states,remaining:receipt.unclosed.length,neutralPhases,neutralStates,maxBits};
}
module.exports={replay};if(require.main===module)console.log(JSON.stringify(replay(),null,2));
