'use strict';
const {choose,range,tr}=require('./box.cjs');
const {census}=require('./dense.cjs');
const {scorer:fast}=require('./fast-price.cjs');
const {parseExact,scorer:ordered,controls}=require('./price.cjs');
const verts=tr[7].map(t=>t.reduce((a,v)=>a|1<<v,0));
const idx=choose(range(7),2).map(t=>t.reduce((a,v)=>a|1<<v,0));
const masks=ps=>ps.map(p=>[p|0,Math.floor(p/4294967296)]);
const incident=masks(idx.map(C=>verts.reduce((s,t,i)=>(C&t)===C?s+2**i:s,0)));
const disjoint=masks(verts.map(C=>verts.reduce((s,t,i)=>(C&t)===0?s+2**i:s,0)));
const pop=new Uint8Array(65536);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>>1]+(i&1);
function size(a,b){return pop[a&65535]+pop[a>>>16]+pop[b]}
function counts(mask,e){
  const lo=mask|0,hi=Math.floor(mask/4294967296);
  let s=0,p2=0,p0=0;
  for(const [l,h] of incident){const n=size(l&lo,h&hi);if(n===5)s++;p2+=n*(n-1)/2}
  let a=lo>>>0,b=hi;
  while(a){let j=31-Math.clz32(a&-a);const [l,h]=disjoint[j];p0+=size(l&lo,h&hi);a=(a&(a-1))>>>0}
  while(b){let j=32+31-Math.clz32(b&-b);const [l,h]=disjoint[j];p0+=size(l&lo,h&hi);b&=b-1}
  p0/=2;return [e,s,p0,e*(e-1)/2-p0-p2];
}
function id(r){return ((r[0]*32+r[1])*64+r[2])*256+r[3]}
function issue(cert,data,keys,projection=null){
  const selected=new Map(),edges=new Set(),price=fast(cert),literal=ordered(cert);
  for(const r of data.rows){const name=r.slice(0,4).join(',');if(keys.has(name)){edges.add(r[0]);selected.set(id(r),{profile:r.slice(0,4),labelled:r[4],count420:0,marked:0,maximum:null,witness:null})}}
  if(selected.size!==keys.size||!keys.size)throw Error('invalid selection');
  const controls_checked=controls(cert,price);let ordered_checks=0;
  const del=census(Math.min(...edges),Math.max(...edges),(mask,e,t,w)=>{
    if(!edges.has(e))return;
    const feats=counts(mask,e),r=selected.get(id(feats));if(!r)return;
    const v=price(mask);if(v.edges!==e||v.p0!==feats[2]||v.p1!==feats[3]||v.total>BigInt(cert.bound_numerator_unreduced))throw Error('independent incidence or coefficient failure');
    if(r.marked++%233===0){if(literal(mask).total!==v.total)throw Error('ordered coefficient mismatch');ordered_checks++}
    const weight=7*w*(420/t);
    if(projection){const value=projection(mask);if(!Number.isInteger(value))throw Error('nonintegral observable');
      const bins=r.bins??={},bin=bins[value]??={count420:0,maximum:null,witness:null};bin.count420+=weight;
      if(bin.maximum===null||v.total>BigInt(bin.maximum)){bin.maximum=String(v.total);bin.witness=mask}}
    r.count420+=weight;if(r.maximum===null||v.total>BigInt(r.maximum)){r.maximum=String(v.total);r.witness=mask}
  });
  const rows=[...selected.values()];
  for(const r of rows){if(!r.marked||r.count420!==r.labelled*420)throw Error('independent physical count '+r.profile);delete r.count420;if(projection){
      let n=0;for(const b of Object.values(r.bins)){if(b.count420%420)throw Error('nonintegral projection orbit');
        b.labelled=b.count420/420;delete b.count420;n+=b.labelled}if(n!==r.labelled)throw Error('projection coverage')}}
  return {controls_checked,ordered_checks,parent_classes:del.classes,covered_edge_counts:[...edges],rows};
}
module.exports={counts,id,issue};
if(require.main===module){
  const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path'),raw=fs.readFileSync(process.argv[2]);
  if(crypto.createHash('sha256').update(raw).digest('hex')!=='36f31cb3e30fa353c83a4a23b20cfed5846594d9983cd4f881ec7cf4cdc18625')throw Error('wrong certificate');
  const data=JSON.parse(fs.readFileSync(path.join(__dirname,'joint-pair-moments.json'))),keys=new Set(process.argv.slice(3));
  console.log(JSON.stringify(issue(parseExact(raw.toString('utf8')),data,keys),null,2));
}
