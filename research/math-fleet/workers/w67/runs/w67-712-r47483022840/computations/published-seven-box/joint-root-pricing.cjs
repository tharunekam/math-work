'use strict';
const {initialize}=require('./active-pair-margin.cjs');
const {optimize}=require('./general-moment-margin.cjs');
const {issue}=require('./price-selected-moments.cjs');
const {statistics}=require('./four-root-statistics.cjs');
function advance(cert,physical,rootData,star,dense,strata,base,wide,single,prior,types=[5,6]){
  if(types.length!==2||new Set(types).size!==2)throw Error('need two different rooted types');
  const state=initialize(star,dense,strata,base),root=new Map(rootData.rows.map(r=>[r.profile.join(','),r])),splits=new Map();
  function register(r){const k=r.profile.join(',');const price=BigInt(r.maximum);
    if(root.get(k).labelled!==r.labelled)throw Error('bad physical profile population');
    if(state.ref.has(k)&&state.ref.get(k)!==price)throw Error('different independent prices for one profile');
    state.ref.set(k,price);return k;}
  wide.forEach(p=>p.selected.rows.forEach(register));
  for(const p of single)for(const r of p.selected.rows)splits.set(register(r),{type:p.type,bins:r.bins,labelled:r.labelled});
  function add(s){for(const r of s.rows){const k=register(r);if(splits.get(k)?.types)throw Error('twofold repeated projection');
    splits.set(k,{types,bins:r.bins,labelled:r.labelled})}}
  for(const p of prior){if(String(p.types)!==String(types))throw Error('inconsistent type order');add(p.selected)}
  function fit(){return [-1,1].flatMap(od=>[-1,1].flatMap(os=>[-1,1].flatMap(sa=>[-1,1].map(sb=>
    optimize(physical,state.table,state.ref,od,os,[{root:types[0],sign:sa},{root:types[1],sign:sb}],root,splits)))))}
  const old=fit(),keys=new Set(old.flatMap(p=>p.active.filter(a=>a.profile&&!splits.get(a.profile.join(','))?.types).map(a=>a.profile.join(','))));
  if(!keys.size)return {types,rounds:prior.length,complete:true,certificates:old};
  const tmp=new Int32Array(7);const selected=issue(cert,physical,keys,mask=>{
    const h=statistics(mask,tmp),a=h[types[0]],b=h[types[1]];
    if(Math.abs(a)>420||Math.abs(b)>420)throw Error('outside the physical range');
    return (420+a)+841*(420+b);
  });
  add(selected);const after=fit();return {types,round:prior.length,selected,before:old.map(x=>x.upper).sort()[0],
    after:after.map(x=>x.upper).sort()[0],certificates:after};
}
module.exports={advance};
