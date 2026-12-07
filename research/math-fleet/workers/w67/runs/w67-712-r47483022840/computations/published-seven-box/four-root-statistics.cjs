'use strict';
const {range,choose,pos,tr}=require('./box.cjs');
const {census}=require('./dense.cjs');
const {counts,id}=require('./price-selected-moments.cjs');
const vertices=range(7),parts=choose(vertices,4),masks=[];
const pop=new Uint8Array(65536);for(let i=1;i<pop.length;i++)pop[i]=pop[i>>>1]+(i&1);
for(const Q of parts){
  const R=vertices.filter(v=>!Q.includes(v)),opposite=Q.map(v=>pos(7,Q.filter(z=>z!==v)));
  const complement=pos(7,R),pairs=choose(R,2);
  const crossed=Q.map(v=>pairs.map(p=>pos(7,[v,...p])));
  const all=[...opposite,complement,...crossed.flat()],tabs=[];
  for(let group=0;group<5;group++){
    const t=new Uint32Array(128);for(let x=1;x<128;x++){const b=x&-x,j=all.indexOf(7*group+31-Math.clz32(b));t[x]=t[x-b]+(j<0?0:2**j)}tabs.push(t)
  }
  masks.push(tabs);
}
function statistics(mask,out=new Int32Array(7)){
  out.fill(0);
  const a=mask&127,b=(mask>>>7)&127,c=(mask>>>14)&127,d=(mask>>>21)&127,f=Math.floor(mask/2**28)&127;
  for(const t of masks){
    const r=t[0][a]+t[1][b]+t[2][c]+t[3][d]+t[4][f],j=pop[r&15],minus=((r>>>4)&1)*3;
    if(j===4)throw Error('forbidden tetrahedron');
    for(let v=0;v<4;v++)out[2*j-((r>>>v)&1)]+=pop[(r>>>(5+3*v))&7]-minus;
  }
  return out;
}
function direct(mask){
  const has=(x)=>Math.floor(mask/2**pos(7,x))%2;
  const s=Array(7).fill(0);
  for(const Q of parts){const R=vertices.filter(v=>!Q.includes(v));const j=choose(Q,3).filter(t=>has(t)).length;
    for(const v of Q){const k=j+choose(Q.filter(z=>z!==v),2).filter(t=>has([v,...t])).length;
      s[k]+=choose(R,2).reduce((t,z)=>t+has([v,...z]),0)-3*has(R)}
  }
  return s;
}
function bounds(physical){
  const types=new Map(physical.rows.map(r=>[id(r),{profile:r.slice(0,4),labelled:r[4],count420:0,low:Array(7).fill(1e5),high:Array(7).fill(-1e5)}]));
  let marked=0,independent=0;const x=new Int32Array(7);
  const six=census(0,23,(mask,e,t,w)=>{
    const r=types.get(id(counts(mask,e)));if(!r)throw Error('missing physical moment row');
    statistics(mask,x);if(x.reduce((a,b)=>a+b,0)!==0)throw Error('unrestricted sampling identity');
    if(marked++%11687===0){const y=direct(mask);for(let i=0;i<7;i++)if(x[i]!==y[i])throw Error('ordered four-root implementation');independent++}
    for(let i=0;i<7;i++){if(x[i]<r.low[i])r.low[i]=x[i];if(x[i]>r.high[i])r.high[i]=x[i]}
    r.count420+=7*w*(420/t);
  });
  for(const r of types.values()){if(r.count420!==420*r.labelled)throw Error('physical multiplicity discrepancy');delete r.count420}
  return {marked,independent,six_parents:six.classes,classes:types.size,rows:[...types.values()]};
}
module.exports={statistics,direct,bounds};
if(require.main===module){const fs=require('node:fs'),path=require('node:path');console.log(JSON.stringify(bounds(JSON.parse(fs.readFileSync(path.join(__dirname,'joint-pair-moments.json'))))))}
