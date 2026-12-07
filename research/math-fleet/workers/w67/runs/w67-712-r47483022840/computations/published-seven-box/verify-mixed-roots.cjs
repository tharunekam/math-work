'use strict';
const {initialize}=require('./active-pair-margin.cjs');
const mixed=require('./mixed-pair-margin.cjs');
const general=require('./general-moment-margin.cjs');
function replay(data,rootData,state,storedMixed,storedRoot){
  const root=new Map(rootData.rows.map(r=>[r.profile.join(','),r]));
  const verify=(a,b,fields)=>{for(const k of fields)if(JSON.stringify(a[k])!==JSON.stringify(b[k]))throw Error('replay mismatch '+k)};
  const fields=['numerators','denominator','active','dual','dual_denominator','upper','lower'];
  for(const v of storedMixed){const a=mixed.optimize(data,state.table,v.disjoint_sign,v.stationarity_sign,state.ref,true,v.codegree_pair_sign);verify(a,v,fields)}
  for(const v of [storedRoot.univariate,storedRoot.joint]){const a=general.optimize(data,state.table,state.ref,v.disjoint_sign,v.stationarity_sign,v.extra,root);verify(a,v,[...fields,'polynomial_low_to_high'])}
  return {exact_certificates:storedMixed.length+2,signs:storedMixed.map(v=>[v.disjoint_sign,v.stationarity_sign,v.codegree_pair_sign]),physical_classes:data.rows.length,rooted_classes:root.size};
}
module.exports={replay};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p)));
  const prior=Array.from({length:11},(_,i)=>read('active-moments/round-'+String(i).padStart(2,'0')+'.json'));
  const state=initialize(read('envelope-3.json'),Array.from({length:8},(_,i)=>read('dense-'+(i+16)+'.json')),Array.from({length:5},(_,i)=>read('pair-price-'+(i+19)+'.json')),prior);
  console.log(JSON.stringify(replay(read('joint-pair-moments.json'),read('four-root-statistics.json'),state,read('mixed-moment-first11.json'),read('rooted-moment-trials.json')),null,2));
}
