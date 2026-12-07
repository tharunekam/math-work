'use strict';
const {issue}=require('./price-selected-moments.cjs');
const {statistics}=require('./four-root-statistics.cjs');
const {initialize}=require('./active-pair-margin.cjs');
const {optimize}=require('./general-moment-margin.cjs');
function advance(cert,physical,rootData,star,dense,strata,base,wide,prior,type=5){
  const state=initialize(star,dense,strata,base.concat(wide)),root=new Map(rootData.rows.map(r=>[r.profile.join(','),r])),splits=new Map();
  function add(s){for(const r of s.rows){
    const k=r.profile.join(',');if(splits.has(k))throw Error('duplicate projected profile');
    const a=root.get(k);if(a.labelled!==r.labelled)throw Error('raw physical count');
    state.ref.set(k,BigInt(r.maximum));splits.set(k,{type,bins:r.bins,labelled:r.labelled});
  }}
  for(const p of prior){if(p.type!==type)throw Error('different rooted statistic');add(p.selected)}
  function fit(){return [-1,1].flatMap(od=>[-1,1].flatMap(os=>[-1,1].map(sign=>optimize(physical,state.table,state.ref,od,os,[{root:type,sign}],root,splits))))}
  const before=fit(),keys=new Set(before.flatMap(v=>v.active.filter(a=>a.profile&&!splits.has(a.profile.join(','))).map(a=>a.profile.join(','))));
  if(!keys.size)return {type,rounds:prior.length,complete:true,certificates:before};
  const scratch=new Int32Array(7);
  const selected=issue(cert,physical,keys,m=>statistics(m,scratch)[type]);
  add(selected);const after=fit();
  return {type,round:prior.length,before:before.map(c=>c.upper).sort()[0],after:after.map(c=>c.upper).sort()[0],selected,certificates:after};
}
module.exports={advance};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path'),raw=fs.readFileSync(process.argv[2]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('incorrect certificate');
  const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p)));
  const prior=process.argv.slice(3).map(read);
  const result=advance(require('./price.cjs').parseExact(raw.toString('utf8')),read('joint-pair-moments.json'),read('four-root-statistics.json'),read('envelope-3.json'),Array.from({length:8},(_,i)=>read('dense-'+(16+i)+'.json')),Array.from({length:5},(_,i)=>read('pair-price-'+(19+i)+'.json')),Array.from({length:11},(_,i)=>read('active-moments/round-'+String(i).padStart(2,'0')+'.json')),Array.from({length:4},(_,i)=>read('near-active/band-'+i+'.json')),prior);
  console.log(JSON.stringify(result,null,2));
}
