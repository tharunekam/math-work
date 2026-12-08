'use strict';
const {coarse,optimize}=require('./pair-moment-margin.cjs');
const {issue}=require('./price-selected-moments.cjs');
function initialize(star,dense,strata,previous){
  const table=coarse(star,dense),ref=new Map();
  for(const set of strata)for(const [k,v] of Object.entries(set.profiles))ref.set(k,BigInt(v.maximum));
  for(const packet of previous)for(const row of packet.selected.rows){
    const k=row.profile.join(',');if(ref.has(k))throw Error('duplicate active price '+k);
    ref.set(k,BigInt(row.maximum));
  }
  return {table,ref};
}
function solve(state,physical){return [-1,1].flatMap(a=>[-1,1].map(b=>optimize(physical,state.table,a,b,state.ref,true)))}
function next(cert,physical,state,round){
  const results=solve(state,physical);
  const strongest=rs=>rs.reduce((v,r)=>r.upper<v.upper?r:v);
  const candidates=new Set(results.flatMap(r=>r.active.filter(a=>a.profile&&!state.ref.has(a.profile.join(','))).map(a=>a.profile.join(','))));
  const complete_strata=[19,20,21,22,23];
  if(!candidates.size)return {rounds:round,complete_strata,all_optimal_supports_exact:true,results};
  const packet=issue(cert,physical,candidates);
  for(const r of packet.rows)state.ref.set(r.profile.join(','),BigInt(r.maximum));
  const after=solve(state,physical);
  return {round,complete_strata,before:strongest(results).upper,after:strongest(after).upper,selected:packet,feasible_certificates:after};
}
module.exports={initialize,next,solve};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
  const raw=fs.readFileSync(process.argv[2]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('incorrect release certificate');
  const cert=require('./price.cjs').parseExact(raw.toString('utf8')),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n)));
  const data=read('joint-pair-moments.json'),previous=process.argv.slice(3).map(n=>read(n)).sort((a,b)=>a.round-b.round);
  previous.forEach((v,i)=>{if(v.round!==i)throw Error('incomplete previous rounds')});
  const state=initialize(read('envelope-3.json'),Array.from({length:8},(_,i)=>read('dense-'+(16+i)+'.json')),
    Array.from({length:5},(_,i)=>read('pair-price-'+(19+i)+'.json')),previous);
  console.log(JSON.stringify(next(cert,data,state,previous.length),null,2));
}
