"use strict";

// Use the normal permutation graph with just one original scalar interval.
function slice(model,scalar,planes,cell,from,limit){
 if(!Number.isSafeInteger(cell)||cell<0||cell>=scalar.cuts.length||!Number.isSafeInteger(from)||from<0||!Number.isSafeInteger(limit)||limit<1)throw Error("slice coordinates");
 const source={...scalar,cuts:[scalar.cuts[cell]]},words=[],stop={};
 let visited=0,exhausted=true,graph=null;
 try{graph=model.search(source,planes,(_full,word,rank)=>{
   if(rank!==visited)throw Error("noncontiguous graph enumeration");
   visited++;
   if(rank<from)return;
   if(words.length===limit){exhausted=false;throw stop;}
   words.push(word);
 });}catch(e){if(e!==stop)throw e;}
 if(visited<from)throw Error("cursor beyond the full word list");
 return {n:49,L:44,cell,from,limit,exhausted,graph,words};
}
module.exports={slice};
if(require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 const native=path.resolve(__dirname,"../order49-native-44"),read=k=>fs.readFileSync(path.join(native,k),"utf8");
 const model=require(path.join(native,"stream.js")).factory(k=>read("engine/"+k),44),scalar=require("./scalar.json");
 const bank=[...JSON.parse(read("bank/baseline/initial.json"))];
 for(let i=0;i<113;i+=8)bank.push(...JSON.parse(read("bank/part-"+i+"/planes-"+i+".json")));
 if(bank.length!==124)throw Error("support count");
 const w=slice(model,scalar,bank,Number(process.argv[2]),Number(process.argv[3]||0),Number(process.argv[4]||500));
 console.log(JSON.stringify(w));
}
