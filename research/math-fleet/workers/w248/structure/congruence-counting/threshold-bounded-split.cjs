'use strict';
const {frame,check}=require('./euclidean-translation-certificates.cjs');
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
const mod=(x,n)=>(x%n+n)%n;
function threshold(n,stop){
 let best=null,examined=0;
 for(let z=1;z<=230;z++)for(let x=-z;x<=z;x++){
  const f=frame(n,z,x);if(!f)continue;examined++;
  const e=mod(f.b,n),b=Math.min(e,n-e);
  if(b<f.cost)continue;
  const cutoff=Math.ceil((b+f.cost)/2);
  if(best&&cutoff>=best.cutoff)continue;
  const k=e===b?cutoff:-cutoff;let tail=mod(k-e,n);if(2*tail>n)tail-=n;
  const cost=f.cost+Math.abs(tail);if(cost>cutoff)throw Error('cutoff derivation');
  check(n,k,z,x,tail,cost);best={cutoff,z,x,tail,cost,sign:e===b?1:-1,absoluteResidue:b,frameCost:f.cost};
  if(cutoff<=stop)return {best,examined};
 }return {best,examined};
}
function reduce(raw,start,end,known=33){
 const rows=[],totals={physical:0,prior:0,volume:0,frame:0,left:0},max=Math.min(end,raw.byLevel.length);
 for(const [n,rs] of raw.byLevel.slice(start,max)){
  let old=0,vol=0;const todo=[];
  for(const r of rs){if(r[3]<=known){old++;continue;}if(r.slice(0,2).some(k=>k<64&&smallK(n,k).diameterTooLarge)){vol++;continue;}todo.push(r);}
  const bound=todo.length?threshold(n,Math.min(...todo.map(r=>Math.max(r[0],r[1])))):{best:null,examined:0};
  const left=todo.filter(r=>!bound.best||Math.max(r[0],r[1])<bound.best.cutoff);
  const paid=todo.length-left.length;totals.physical+=rs.length;totals.prior+=old;totals.volume+=vol;totals.frame+=paid;totals.left+=left.length;
  rows.push({n,physical:rs.length,old,volume:vol,frame:paid,...bound,left});
 }
 return {start,end:max,known,totals,rows};
}
if(require.main===module){const fs=require('node:fs'),[name,start,end,known]=process.argv.slice(2);console.log(JSON.stringify(reduce(JSON.parse(fs.readFileSync(name,'utf8')),Number(start),Number(end),Number(known||33))));}
module.exports={reduce,threshold};