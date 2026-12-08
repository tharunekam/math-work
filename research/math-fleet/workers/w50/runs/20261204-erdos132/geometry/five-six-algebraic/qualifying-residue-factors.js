'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const {records,population}=require('./residue-scan.js');
function qualifying(model,table,p,u,B=records(model)){
 const K=primeAlgebra(p),cut=model===0?10:6,full=table.factors,cache=new Map(),entries=new Map(),pow=[1],base=[],infty=[],zero=[];
 for(const [i,row] of full.entries()){const f=[];let degree=0;for(const [a,b,c] of row.poly){while(pow.length<=a)pow.push(pow.at(-1)*u%p);f[b]=K.red((f[b]||0)+pow[a]*Number(c));degree=Math.max(degree,b);}
  for(let j=0;j<f.length;j++)f[j]??=0;K.trim(f);if(!f.length){base.push(i);continue;}if(f.length<=degree)infty.push(i);if(!f[0])zero.push(i);const w=K.monic(f),key=w.join();
  if(!cache.has(key))cache.set(key,K.factor(w));for(const h of cache.get(key)){if(h.length===2&&!h[0])continue;const k=h.join();if(!entries.has(k))entries.set(k,[]);entries.get(k).push(i);}}
 const ids=bank=>new Set(bank.flatMap(j=>full[j].ids)),parts=[];
 if(ids(base).size>=cut)return {p,u,unrestricted:true};
 for(const [tag,v] of [['zero',zero],['infinity',infty],...entries]){
  const fs=[...base,...v];const s=ids(fs);if(s.size<cut)continue;
  if(tag!=='zero'&&tag!=='infinity'){const r=population(K,model,u,tag.split(',').map(Number),s,B);if(r.upper<17)continue;}
  parts.push({factor:tag,components:fs.sort((a,b)=>a-b),ids:[...s].sort((a,b)=>a-b)});
 }
 return {p,u,parts};
}
function supports(h,model,data,primes,tries=4){const B=records(model),fields=[],limit=model===0?10:6,seen=new Set();for(const p of primes){
 const K=primeAlgebra(p),v=h.map(x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p)));for(let u=2;u<p-1;u++){if(u>K.inv(u))continue;const x=K.red(u+K.inv(u));let a=0;for(let i=v.length-1;i>=0;i--)a=(a*x+v[i])%p;if(a||seen.has(p))continue;seen.add(p);fields.push(qualifying(model,data,p,u,B));break;}if(fields.length>=tries)break;}
 let groups=null,pool=null;
 for(const z of fields){if(z.unrestricted)continue;const alive=new Set(z.parts.flatMap(d=>d.components));pool=pool===null?alive:new Set([...pool].filter(x=>alive.has(x)));const pending=[];
  for(const row of z.parts){const s=new Set(row.ids);if(groups===null)pending.push(row.ids);else for(const prev of groups){const h=prev.filter(i=>s.has(i));if(h.length>=limit)pending.push(h);}}
  const unique=[...new Map(pending.map(ids=>[ids.join(),ids])).values()].sort((a,b)=>b.length-a.length),kept=[];for(const row of unique)if(!kept.some(s=>row.every(i=>s.has(i))))kept.push(new Set(row));groups=kept.map(z=>[...z]);}
 return {model,h,fields,retainedFactorIds:pool===null?null:[...pool].sort((a,b)=>a-b),retainedRecordGroups:groups};
}
module.exports={qualifying,supports};
