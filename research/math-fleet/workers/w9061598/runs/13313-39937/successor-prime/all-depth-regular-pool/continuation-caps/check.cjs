"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {packingData}=require("../packing.cjs");
const {extended,seed}=require("../../replay-rank-five-2p50.cjs");
const bits=x=>x.toString(2).length;
function preparePaths(data){
const scale=64, byQ=new Map(data.map(q=>[q.p,{...q,weight:(BigInt(q.p)**64n).toString(2).length+64*(q.w-q.p.toString(2).length)}]));
const parents=new Set(data.flatMap(q=>q.support)),children=new Map(),pure=[];
for(const t of parents)children.set(t,[]);
for(const q of byQ.values())if(q.support.length===0)pure.push(q);else for(const t of q.support)children.get(t).push(q);
function binaryVal(x){let a=0;while(x%2===0){a++;x/=2}return a}
const core=[3,5,7,19,31,223,607],coreP=core.reduce((a,x)=>a*BigInt(x),1n),coreV=core.reduce((a,x)=>a+binaryVal(x+1),0);
const alternatives=[];
for(const mode of ['largest','smallest','crowded','unique']){
  const kids=new Map(),roots=[],vals=new Map(),counts=new Map();
  for(const t of parents)kids.set(t,[]);
  for(const q of byQ.values()){const sup=q.support;if(!sup.length){roots.push(q);continue}
   let t=mode==='largest'?sup.at(-1):mode==='smallest'?sup[0]:sup.reduce((a,b)=>((mode==='crowded'?1:-1)*(children.get(a).length-children.get(b).length)>0?a:b));
   kids.get(t).push(q);
  }
  for(const q of [...byQ.values()].reverse()){let best=0,count=0;for(const c of kids.get(q.p)||[]){best=Math.max(best,vals.get(c.p));count=Math.max(count,counts.get(c.p))}
   vals.set(q.p,best+q.weight);counts.set(q.p,count+1);
  }
  function options(t,last){let best=0,count=0;for(const q of kids.get(t)||[]){if(q.p<=last)continue;best=Math.max(best,vals.get(q.p));count=Math.max(count,counts.get(q.p))}return [best,count]}
  function pureOptions(last){let best=0,count=0;for(const q of roots){if(q.p<=last)continue;best+=vals.get(q.p);count+=counts.get(q.p)}return [best,count]}
  alternatives.push({mode,options,pureOptions});
}
return function checkRows(rows){let max=0,maxCount=0,above=0,attaining=null,countWitness=null,rare=[];
  for(const row of rows){let P=coreP,v=coreV;const tips=new Set([223,607]);for(const p of row){const q=byQ.get(p);if(!q)throw Error('prefix label cannot occur '+p);for(const t of q.support)tips.delete(t);tips.add(p);P*=BigInt(p);v+=binaryVal(p+1)}
  const prefix=989+bits(P)+v,last=row.at(-1);let best=Infinity,n=Infinity;
  for(const alt of alternatives){let [w,k]=alt.pureOptions(last);for(const t of tips){const [x,y]=alt.options(t,last);w+=x;k+=y}best=Math.min(best,prefix+Math.ceil(w/scale));n=Math.min(n,k)}
  if(best>=3329){above++;rare.push([row,best,n])}
  if(best>max){max=best;attaining=row}if(n>maxCount){maxCount=n;countWitness=row}
  }
 return {rows:rows.length,max,maxCount,above,attaining,countWitness,rare};
};
}
const labels=JSON.parse(fs.readFileSync(path.join(__dirname,"../pool-50.json"),"utf8")).labels;
const verify=preparePaths(packingData(labels).rows);
function perSeed(i){ const result=extended.boundedExtension(seed.kept.slice(i,i+1),23,2**50-1);return {seed:i,...verify(result.fullRows)}; }
if(require.main===module){for(const file of fs.readdirSync(__dirname).filter(x=>/^caps-\d+-\d+\.json$/.test(x))){ for(const saved of JSON.parse(fs.readFileSync(path.join(__dirname,file),"utf8")))assert.deepEqual(perSeed(saved.seed),saved);console.log(file);}}
module.exports={perSeed,preparePaths};
