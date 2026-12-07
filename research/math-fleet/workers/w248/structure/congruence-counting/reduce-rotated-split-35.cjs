'use strict';
const {level}=require('./euclidean-translation-certificates.cjs'),{smallK}=require('./verify-principal-and-cusp-through-50.cjs');
function reduce(packet,start,end){
 const rows=[],totals={physical:0,prior33:0,volume:0,frame:0,remaining:0},max=Math.min(end,packet.byLevel.length);
 for(const [n,rs] of packet.byLevel.slice(start,max)){
  const todo=[],ks=new Set();let old=0,volume=0;
  for(const r of rs){totals.physical++;if(r[3]<=33){old++;totals.prior33++;continue;}
   if(r.slice(0,2).some(k=>k<64&&smallK(n,k).diameterTooLarge)){volume++;totals.volume++;continue;}
   todo.push(r);ks.add(r[0]);ks.add(r[1]);
  }
  const f=level(n,[...ks].sort((a,b)=>a-b)),unresolved=new Set(f.difficult),left=todo.filter(r=>unresolved.has(r[0])&&unresolved.has(r[1]));
  totals.remaining+=left.length;totals.frame+=todo.length-left.length;
  rows.push({n,physical:rs.length,old,volume,exponents:ks.size,short:f.short,equal:f.equal,checkedFrames:f.frames,left});
 }
 if(totals.physical!==totals.prior33+totals.volume+totals.frame+totals.remaining)throw Error('coverage');return {start,end:max,totals,rows};
}
if(require.main===module){const fs=require('node:fs'),[path,start,end]=process.argv.slice(2);console.log(JSON.stringify(reduce(JSON.parse(fs.readFileSync(path,'utf8')),Number(start),Number(end))));}module.exports={reduce};
