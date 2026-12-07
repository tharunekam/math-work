'use strict';
const path=require('node:path'),fs=require('node:fs');
const {readCirclePacket}=require('./read-mixed-circle-census.cjs'),{circleGuarantee}=require('./mixed-terminal-circle-guarantees.cjs');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function decisions(n,k,ring,L){
 const v=circleGuarantee(n,k,ring,L);
 if(v.reason==='mixed')return [k,'mixed',ring[k]];
 const d=v.options.map(o=>o.far!==undefined?[o.D,'diameter',o.far,Math.min(o.far+2,ring[o.far]<0?L+1:ring[o.far])]:[o.D,o.guarantee<192?'undecided':'population',o.T,o.P,o.U]);
 return [k,d.some(x=>x[1]==='undecided')?'undecided':d.every(x=>x[1]==='diameter')?'diameter':'population',d];
}
function verify(source,dir,replay=0){
 let qs=require(path.join(source,'verify-odd-level-split-frames-7001.cjs')).verify().rows.map(({n,ks})=>({n,ks}));
 const check=fs.readFileSync(path.join(dir,'mixed-circle-physical-differential.jsonl'),'utf8').trim().split('\n').map(JSON.parse);
 for(const [i,L]of [54,56,58].entries()){
  const {meta,levels}=readCirclePacket(L,dir),counts={mixed:0,diameter:0,population:0,undecided:0},next=[],details=[];let total=0;
  for(const {n,ks}of qs){
   const ring=levels.get(n);if(!ring)throw Error('missing original level');
   const w=ks.map(k=>decisions(n,k,ring,L)),keep=w.filter(a=>a[1]==='undecided').map(a=>a[0]);
   for(const a of w){counts[a[1]]++;total++;}
   if(keep.length)next.push({n,ks:keep});if(replay===L)details.push({n,rows:w});
  }
  const row={L,moduli:levels.size,queries:total,modularRowPairs:meta.matches,topPairComparisons:meta.comparisons,counts};
  if(!equal(row,check[i])||levels.size!==qs.length)throw Error('recorded exact first-pass decisions');
  if(replay===L){const s=require(path.join(source,'opposite-terminal-population-sieve.cjs')).sieve(qs,L,192);
   if(!equal(s.details,details)||!equal(s.counts,counts)||s.source.rowMatches!==meta.matches||s.source.matrixComparisons!==meta.comparisons)throw Error('independent integral enumeration');}
  qs=next;
 }
 return check;
}
if(require.main===module)console.log(JSON.stringify(verify(process.env.W248_SOURCE_DIR||__dirname,process.env.W248_PACKET_DIR||__dirname,+process.argv[2]||0)));
module.exports={verify};
