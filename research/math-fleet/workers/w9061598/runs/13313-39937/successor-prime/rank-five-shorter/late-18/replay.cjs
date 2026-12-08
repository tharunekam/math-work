"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {collectRows}=require("../directed.cjs"),{first,after}=require("../extend.cjs"),{geometry}=require("../../rank-five-18-spare/geometry.cjs");
const {checkRootProduct,exactFloorRoot,rootFilter}=require("../../rank-five-18-spare/rank-five-roots.cjs");
const prior=collectRows(),terminal=[],ledger=[],lengths={};
for(const length of [14,15,16,17]){
 let inp=first(prior,length);
 for(let stage=2;stage<=18-length;stage++){
  const actual=[];
  for(let i=0;i<inp.length;i+=64){
   const r=read("../level-"+stage+"-"+length+"/range-"+String(i).padStart(4,"0")+".json");
   assert.deepEqual([r.length,r.stage,r.start,r.end,r.total],[length,stage,i,Math.min(i+64,inp.length),inp.length]);
   for(const [k,z] of r.records.entries())assert.deepEqual({origin:z.origin,suffix:z.suffix,row:z.row},inp[i+k]);
   actual.push(...r.records);
  }
  const next=after(actual);
  ledger.push({originLength:length,level:stage,input:actual.length,unresolved:actual.filter(x=>x.decision.startsWith("open")).length,
   excluded:actual.filter(x=>x.decision==="excluded"||x.decision==="overabundant"||x.decision==="enumerated"&&!x.named.length&&!x.forms.length).length,
   named:next.length,symbolic:actual.filter(x=>x.forms?.length).length,intervals:actual.reduce((a,x)=>a+(x.forms||[]).length,0)});
  inp=next;
 }
 lengths[length]=inp.length;terminal.push(...inp);
}
const sha=s=>crypto.createHash("sha256").update(s).digest("hex"),old=read("../../rank-five-19-regular/complete.json");
const g=geometry(terminal.map(x=>x.row),old.pool,sha),data=read("geometry.json");
assert.deepEqual(g,data.geometry);assert.deepEqual(ledger,data.led);assert.deepEqual(lengths,data.originLengthCounts);
assert.equal(new Set(terminal.map(z=>z.row.join(","))).size,data.uniqueRows);
const plan=read("../../rank-five-18-spare/trace-plan.json"),oldRoots=read("../../rank-five-18-spare/roots-complete.json").products;
assert.equal(g.discriminants.filter(q=>!plan.discriminants.includes(q)).length,data.numberNewDiscriminants);
assert.deepEqual(g.tipProducts.filter(q=>!oldRoots.includes(q)),data.newTipProducts);
const C=BigInt(plan.C),filter=process.argv.includes("--full-roots")?rootFilter(C,63):null;
for(const tip of data.newTipProducts){
 const v=read("root-"+tip+".json");assert.equal(v.tip,tip);assert.deepEqual(v.hits,[]);
 if(filter)assert.deepEqual(checkRootProduct(tip,C,filter,exactFloorRoot),v);
}
console.log(data.uniqueRows,"distinct named continuations;",g.subsetTests,"word tests;",g.discriminants.length,"required characters");
