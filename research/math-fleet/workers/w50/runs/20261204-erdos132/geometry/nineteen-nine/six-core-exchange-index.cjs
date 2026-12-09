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

function compileTables(A,order,data){
 const book=new Map(data.entries),constraints=[],n=A.length;if(n!==6)throw Error('six-mark extension expected');
 for(let omit=0;omit<6;omit++){
   const scope=order.map((v,k)=>[v,k]).filter(([v])=>v!==omit),pins=scope.map(([v])=>v),positions=scope.map(([,k])=>k);
   const raw=edges.map(([i,j])=>A[pins[i]][pins[j]]),c=canonical(raw),frame=c.maps[0],names=frame.labels;
   const possible=Array.from({length:6},(_,i)=>new Uint8Array(7**i)),full=possible[5],all=127;
   let oldMask=0;for(const v of raw)oldMask|=1<<v;
   // Seven-color six-subsets need no membership in this smaller catalogue.
   for(let code=0;code<16807;code++){let x=code,mask=oldMask;for(let k=0;k<5;k++){mask|=1<<(x%7);x=Math.floor(x/7);}if(mask===all)full[code]=1;}
   const unused=Array.from({length:7},(_,j)=>j).filter(v=>!names.includes(v));
   for(const option of book.get(c.key)||[]){
     const v=Array.from(option,Number),count=1+Math.max(...v),assignment=names.slice();
     function fill(remaining){
       if(assignment.length>=count){const x=Array(5);for(let j=0;j<5;j++)x[frame.pins[j]]=assignment[v[j]];let code=0;for(const a of x)code=7*code+a;full[code]=1;return;}
       for(const a of remaining){assignment.push(a);fill(remaining.filter(z=>z!==a));assignment.pop();}
     }fill(unused);
   }
   for(let depth=5;depth>0;depth--)for(let code=0;code<possible[depth].length;code++)if(possible[depth][code])possible[depth-1][Math.floor(code/7)]=1;
   constraints.push({positions,possible});
 }
 return constraints;
}

function compile(A,order,data){
 const constraints=compileTables(A,order,data);
 return spokes=>{
   for(const {positions,possible} of constraints){let depth=0,code=0;for(const k of positions){if(k>=spokes.length)break;depth++;code=7*code+spokes[k];}if(!possible[depth][code])return false;}
   return true;
 };
}

module.exports={index,resolver,edges,canonical,compileTables,compile};
