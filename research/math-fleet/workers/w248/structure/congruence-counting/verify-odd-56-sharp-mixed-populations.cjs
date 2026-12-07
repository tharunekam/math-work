'use strict';
const path=require('node:path'),fs=require('node:fs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const read=k=>JSON.parse(fs.readFileSync(path.join(__dirname,k),'utf8'));
function high(z,k){
 const {n,cap}=z,dist=z.mixed.map(r=>r<0?cap+1:r);
 if(z.mixed[k]>=0&&dist[k]<=k)return {reason:'equal signs',distance:dist[k]};
 const lo=Math.min(k+2,dist[k]),hi=Math.min(k+2,z.mixed[k]<0?Infinity:dist[k]);
 for(let e=0;e<dist.length;e++)if(Math.min(e+2,dist[e])>hi)return {reason:'diameter',witness:e,lower:Math.min(e+2,dist[e]),upper:hi};
 if(lo!==hi||hi>cap)throw Error('open high level');let T=0,P=0,neg=0;
 for(let i=0;i<n;i++){const e=Math.min(i,n-i),a=Math.min(e,dist[e]),b=Math.min(e+2,dist[e]);if(a>hi||b>hi)throw Error('diameter');
  T+=Number(a===hi)+Number(b===hi);P+=Number(a===hi-1)+Number(b===hi-1);if(i&&b===hi)neg++;}
 return {reason:'population',D:hi,T,P:P+4*neg,cyclicPreceding:P,negativeTerminal:neg};
}
function finalRows(stage,pool,tor,physical){
 const list=[];for(const z of stage)for(const [k,tag,opts] of z.rows){if(tag!=='undecided')continue;const n=z.n;let bounds;
  if(pool.has(n)){const w=high(pool.get(n),k);if(w.reason!=='population'){list.push({n,k,...w});continue;}bounds=[[w.D,w.T,w.P]];}
  else bounds=opts.filter(r=>r[1]==='undecided').map(r=>[r[0],r[2],r[3]]);
  if(!bounds.length)throw Error('empty conditional diameter');
  if(n===2899&&bounds.every(v=>v[0]<=56)){if(tor.n!==n||tor.cap!==56||!tor.rows.some(r=>r[0]===222&&r[1]===null))throw Error('diagonal');list.push({n,k,reason:'diagonal',unit:222});continue;}
  if(n===1713){const {D,terminal:T,preceding:P,splits}=physical.levels.find(r=>r.n===n);if(!eq([D,T,P,splits],[52,22,640,[51]])||k!==51)throw Error('sharp physical level');list.push({n,k,reason:'sharp',D,T,P});continue;}
  if(bounds.some(([D,T,P])=>T<=22||P<=640))throw Error('smaller unresolved population '+[n,k,JSON.stringify(bounds)]);list.push({n,k,reason:'strict',bounds});
 }return list;
}
function verify(replay=false){
 const {frame,check}=require('./euclidean-translation-certificates.cjs'),{smallK}=require('./verify-principal-and-cusp-through-50.cjs');
 const levels=read('all-signed-principal-systoles-through-58.json').classes.filter(z=>z.n%2&&z.length>=56&&z.length<=58).sort((a,b)=>a.n-b.n);
 const frames=Array.from({length:8},(_,i)=>read('odd-56-frames-'+100*i+'.json')).flat();
 if(levels.length!==703||levels.some(z=>z.length!==56)||!eq(levels.map(z=>z.n),frames.map(z=>z.n)))throw Error('principal classes');
 for(const z of frames){const {n,best:b}=z,f=frame(n,b.z,b.x),u=(f.b%n+n)%n,e=Math.min(u,n-u);
  if(z.length!==56||f.cost!==b.frameCost||e!==b.absoluteResidue||f.cost>e||b.cutoff!==Math.ceil((e+f.cost)/2)||b.cutoff>66||b.sign!==(u===e?1:-1)||b.cost>b.cutoff)throw Error('frame');
  check(n,b.sign*b.cutoff,b.z,b.x,b.tail,b.cost);const ks=[];for(let k=0;k<b.cutoff;k++)if(!smallK(n,k).diameterTooLarge)ks.push(k);if(!eq(ks,z.ks))throw Error('volume');
 }
 let last=frames.map(({n,ks})=>({n,ks})),details;if(last.reduce((s,z)=>s+z.ks.length,0)!==9755)throw Error('split powers');
 for(const L of [50,52,54,56]){
  const index=read('odd-56-census-'+L+'-index.json');details=index.shards.flatMap(read);if(index.L!==L||index.threshold!==1000000000||!eq(last,details.map(z=>({n:z.n,ks:z.rows.map(a=>a[0])}))))throw Error('stage coverage');
  if(replay){const z=require('./opposite-terminal-population-sieve.cjs').sieve(last,L,index.threshold);if(!eq(z.details,details)||!eq(z.source,index.source)||!eq(z.counts,index.counts))throw Error('stage replay');}
  const next=[];for(const z of details){const ks=[];for(const [k,tag,w] of z.rows){
   if(tag==='mixed'&&w<=k)continue;if(tag==='diameter'&&w.length&&w.every(a=>a[1]==='diameter'&&a[3]>a[0]))continue;if(tag!=='undecided')throw Error('unsupported exclusion');ks.push(k);}if(ks.length)next.push({n:z.n,ks});}last=next;
 }
 if(last.length!==39||last.reduce((s,z)=>s+z.ks.length,0)!==56)throw Error('residual coverage');
 const ns=[3527,3633,3637,3645,3677,3771,3905,3927,3953,3957,3963,4003,4287],pool=new Map(ns.map(n=>[n,read('odd-56-high-circle-'+n+'.json')]));
 if(replay){const t=new Map(ns.map(n=>[n,new Uint8Array(1+Math.floor(n/2)).fill(255)]));
  const src=require('./positive-direction-integral-census.cjs').denseCongruenceClasses(29,3527,0,2**20,null,(n,s,a,b,c,d,len)=>{if(len>58)return;let e=Math.abs((b*c-a*d)%n);e=Math.min(e,n-e);const r=t.get(n);r[e]=Math.min(r[e],len);},{translationsOnly:true,acceptLevel:n=>t.has(n)});delete src.levels;
  if(!eq(src,read('odd-56-high-circles-dense-census.json')))throw Error('radius 58 census');for(const [n,a]of t)if(!eq([...a].map(x=>x===255?-1:x),pool.get(n).mixed))throw Error('radius 58 circle');}
 const tor=read('odd-56-torus-2899-56.json');if(replay&&!eq(tor,require('./compact-projective-flag-distance.cjs').torusDistancesCompact(2899,56)))throw Error('diagonal replay');
 const rows=finalRows(details,pool,tor,read('all-opposite-terminal-splits-50.json'));if(!eq(rows,read('odd-56-sharp-mixed-populations.json')))throw Error('literal final record');
 const evidence=read('odd-56-physical-diameter-obstructions.json'),dead=new Set();
 for(const r of evidence){if(r.results.length!==1||r.results[0].distance!==null||r.results[0].shortestCuts!==0||r.results[0].witnessLeft!==null)throw Error('incomplete obstruction');
  if(replay&&!eq(r,require('./direct-projective-midpoint-distances.cjs').midpointDistances(r.n,r.cap,r.results.map(t=>t.matrix))))throw Error('exact physical target replay');
  const group=rows.filter(v=>v.n===r.n&&v.reason==='strict');if(!group.length||group.some(v=>v.bounds.some(o=>o[0]>r.cap)))throw Error('mismatched cutoff');dead.add(r.n);}
 const live=rows.filter(v=>(v.reason==='strict'||v.reason==='sharp')&&!dead.has(v.n)),other=live.flatMap(v=>v.bounds||[]);
 const summary={candidateLevels:[...new Set(live.map(v=>v.n))],possiblePowers:live.map(v=>[v.n,v.k,v.reason==='sharp'?v.D:v.bounds[0][0]]),confirmedSharp:{n:1713,T:22,P:640},otherBounds:{T:Math.min(...other.map(v=>v[1])),P:Math.min(...other.map(v=>v[2]))}};
 if(dead.size!==12||summary.candidateLevels.length!==14||summary.possiblePowers.length!==16||!eq(summary,read('odd-56-fourteen-levels.json')))throw Error('final fourteen levels');
 return {principalLevels:703,possiblePowers:9755,residualPowers:rows.length,sharpLevel:1713,T:22,P:640,otherTerminalLower:summary.otherBounds.T,otherPrecedingLower:summary.otherBounds.P};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={high,finalRows,verify};
