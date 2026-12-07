'use strict';
const {physicalSignedMoments}=require('./physical-signed-moment-bfs.cjs');
const base=require('./integral-signed-moments-through-29.json').rows,shards=["signed-moments-r29-levels-1341-1440.json","signed-moments-r29-levels-1441-1580.json","signed-moments-r29-levels-1581-1800.json","signed-moments-r29-levels-1801-2300.json","signed-moments-r29-levels-2301-3300.json","signed-moments-r29-levels-3301-5000.json","signed-moments-r29-levels-5001-10232.json"],packets=["physical-signed-moments-29-1347-1373.json","physical-signed-moments-29-1359-1385.json","physical-signed-moments-29-1413-1441.json","physical-signed-moments-29-1467-1505.json","physical-signed-moments-29-1731-2378.json","physical-signed-moments-29-5500.json"];
function verify(replay=false){
 const levels=new Map(shards.flatMap(s=>require('./'+s).levels).map(v=>[v.n,v.delta])),max=base.reduce((s,r)=>s+r[1],0);
 const original=packets.flatMap(s=>require('./'+s)),seen=new Set();let vertices=0;
 for(const q of original){if(seen.has(q.n)||q.rows.length!==30)throw Error('duplicate or incomplete');seen.add(q.n);
  const delta=levels.get(q.n)||[];
  for(const [r,g,f,m] of q.rows){const [,dg,df,dm]=delta.find(v=>v[0]===r)||[r,0,'0','0'],b=base[r];
   if(g!==b[1]+dg||BigInt(f)!==BigInt(b[2])+BigInt(df)||BigInt(m)!==BigInt(b[3])+BigInt(dm))throw Error('physical moment discrepancy');}
  if(replay&&JSON.stringify(physicalSignedMoments(q.n,29,max))!==JSON.stringify(q))throw Error('signed BFS replay');vertices+=q.seen;
 }
 for(const n of [1347,1359,1373,1385,1413,1441,1467,1505,1731,2378,5500])if(!seen.has(n))throw Error('missing control');
 const f=require('./ten-fold-integral-fibers-at-2378.json');
 if(f.max!==10||f.projective.length!==1||f.signed.length!==2)throw Error('maximal class');
 for(const x of f.signed){let sum=0n;for(const v of x.lifts){const A=v.A;if(A[0]*A[3]-A[1]*A[2]!==1||A.some((a,i)=>(a-x.endpoint[i])%2378)||v.h!==29)throw Error('integral lift');sum+=BigInt(v.words);}
  if(x.lifts.length!==10||sum!==1280n||String(sum)!==x.signedStrings)throw Error('merged strings');}
 return {levels:original.length,vertices,largestFiber:f.max};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
