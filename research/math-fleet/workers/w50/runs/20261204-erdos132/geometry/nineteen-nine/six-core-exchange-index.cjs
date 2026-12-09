'use strict';
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function perm5(){const p=[],all=[];function visit(mask){if(p.length===5){all.push(p.slice());return;}for(let i=0;i<5;i++)if(!(mask>>i&1)){p.push(i);visit(mask|1<<i);p.pop();}}visit(0);return all;}
const permutations=perm5(),edges=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
function normalize(a){const labels=[];const out=a.map(v=>{if(!labels.includes(v))labels.push(v);return labels.indexOf(v);});return {out,labels};}
function canonical(raw){
 const A=Array.from({length:5},()=>Array(5));edges.forEach(([i,j],k)=>A[i][j]=A[j][i]=raw[k]);let best=null,maps=[];
 for(const p of permutations){const r=normalize(edges.map(([i,j])=>A[p[i]][p[j]])),key=r.out.join('');if(best===null||key<best){best=key;maps=[{pins:p,labels:r.labels}];}else if(key===best)maps.push({pins:p,labels:r.labels});}
 return {key:best,maps};
}
function index(patterns){
 const tables=new Map(),cache=new Map();
 for(const W of patterns){const A=Array.from({length:6},()=>Array(6));let k=0;for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)A[i][j]=A[j][i]=W[k++];
 for(let omit=0;omit<6;omit++){
  const pins=Array.from({length:6},(_,i)=>i).filter(i=>i!==omit),raw=edges.map(([i,j])=>A[pins[i]][pins[j]]),tag=raw.join(',');let c=cache.get(tag);if(!c){c=canonical(raw);cache.set(tag,c);}
  if(!tables.has(c.key))tables.set(c.key,new Set());const bucket=tables.get(c.key);
  for(const f of c.maps){const labels=f.labels.slice(),v=f.pins.map(i=>{const r=A[pins[i]][omit];if(!labels.includes(r))labels.push(r);return labels.indexOf(r);});bucket.add(v.join(''));}
 }}return {entries:[...tables].map(([k,v])=>[k,[...v]])};
}
function resolver(data){
 const book=new Map(data.entries.map(([k,v])=>[k,new Set(v)])),cache=new Map();
 return function accepts(raw,spokes){
  const tag=raw.join(',');let c=cache.get(tag);if(!c){c=canonical(raw);cache.set(tag,c);}const options=book.get(c.key);if(!options)return false;
  const f=c.maps[0],labels=f.labels.slice(),profile=f.pins.map(i=>{const r=spokes[i];if(!labels.includes(r))labels.push(r);return labels.indexOf(r);}).join('');
  return options.has(profile);
 };
}
module.exports={index,resolver,edges,canonical};
