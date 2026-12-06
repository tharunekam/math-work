import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {coverColumns} from "./sparse-column-cover.mjs";
import {rectangle} from "./weight12-certified-windows.mjs";
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));

export function loadWindow(parity,S,T) {
  const full=read("weight12-period-quotas.json"),periods=read("weight12-small-windows/recognized-true-periods.json");
  const unknown=Array.from({length:6},(_,i)=>read("weight12-unknown-support/parts-"+i+".json")).flat();
  const fingerprint=read("weight12-small-windows/partition-"+parity+"-"+S+"-"+T+".json");
  const classes=new Map(fingerprint.groups.map(g=>[g.period,g]));
  const proven=new Set(Object.values(read("weight12-small-windows/proven-factors-214-108.json").group_factors).flat());
  const V=rectangle(parity,S,T),models={};
  assert.equal(V.length,fingerprint.rows);assert(V.length<65536);
  for(const key of Object.keys(full.cases)){
    const M=Number(key),keys=Object.entries(periods).filter(([,t])=>6*M%t===0).map(([p])=>p);
    let free=0;
    for(const g of unknown){
      if(6*M%g.period!==0)continue;
      const match=classes.get(g.period);
      free+=match?match.free:g.free;
      if(match)for(const block of match.display){
        const copies=proven.has(block.part)?1:block.copies;
        for(let i=0;i<copies;i++)keys.push(block.display);
      }
    }
    models[M]={free,keys};
  }
  return {V,models};
}
function makeColumn(V,key) {
  const p=BigInt(key);if(p>V.at(-1))return{cap:1};
  const entries=new Uint16Array(V.length),multiplicities=new Uint16Array(V.length),labels=new Map;
  let width=0,cap=0;
  for(let i=0;i<V.length;i++){const x=V[i]%p;let r=labels.get(x);
    if(r===undefined){r=width++;labels.set(x,r);}
    entries[i]=r;cap=Math.max(cap,++multiplicities[r]);}
  return cap<=2?{cap}:{cap,width,entries};
}
export function confirm(V,model,limit,cache){
  let budget=model.free;const columns=[];
  for(const key of model.keys){if(!cache.has(key))cache.set(key,makeColumn(V,key));
    const c=cache.get(key);if(c.cap<=2)budget+=c.cap;else columns.push(c);}
  try{return coverColumns(V.length,columns,budget,{rounds:16,smallcap:2,pivot:"peak",maxNodes:limit});}
  catch(e){if(!String(e).includes("bound="))throw e;return {feasible:null};}
}
if(process.argv[1] && new URL(import.meta.url).pathname===process.argv[1] && process.argv[2]){
 const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
 const {V,models}=loadWindow(input.p,input.S,input.T),cache=new Map();
 let negative=0;for(const row of input.rows){const result=confirm(V,models[row.M],input.limit,cache);
  assert.equal(result.feasible,row.feasible,"M="+row.M);if(result.feasible===false)negative++;}
 assert.equal(negative,input.closed);console.log(JSON.stringify({verified:true,parity:input.p,rows:input.rows.length,negative}));
}
