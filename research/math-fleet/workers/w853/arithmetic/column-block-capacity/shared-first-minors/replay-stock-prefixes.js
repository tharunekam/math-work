"use strict";
const {verifyShard}=require("../verify-prefix-shard");
const {countEnergies}=require("./energy-histogram");
function join(records){
 const prefixes=[],fact=[1n];for(let k=1;k<31;k++)fact[k]=fact[k-1]*BigInt(k);
 let strict=0n,leaves=0;for(const {p,r} of records){
   const actual=verifyShard(p);
   if(p.n!==31||r.strict!==actual.strict||JSON.stringify(actual)!==JSON.stringify(r)||r.identity!=="0"||r.open!=="0")throw Error("invalid prefix result");
   const pre=p.fixedPrefix||[p.first];
   if(prefixes.some(q=>q.slice(0,Math.min(q.length,pre.length)).join()===pre.slice(0,Math.min(q.length,pre.length)).join()))throw Error("prefix overlap");
   if(BigInt(r.strict)!==fact[30-pre.length])throw Error("invalid cylinder size");
   prefixes.push(pre);strict+=BigInt(r.strict);leaves+=r.leaves;
 }
 const length=Math.max(...prefixes.map(p=>p.length)),fixed=[];
 function expand(p){
   if(p.length===length){fixed.push(p);return;}
   for(let d=1;d<=30;d++)if(!p.includes(d))expand([...p,d]);
 }
 prefixes.forEach(expand);
 const below=countEnergies(31,174,fixed);
 return {n:31,packets:records.length,leaves,strict:String(strict),lowEnergyStrict:below.total};
}
module.exports={join};
if(require.main===module){const fs=require("node:fs"),data=process.argv.slice(2).flatMap(p=>JSON.parse(fs.readFileSync(p,"utf8")));
 console.log(JSON.stringify(join(data)));}
