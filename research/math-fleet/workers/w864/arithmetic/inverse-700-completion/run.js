"use strict";
const fs=require("node:fs");
const {setup,order}=require("../inverse-700/verify");
const old=require("../inverse-700/components.json"),extra=require("./components.json");
const parts={...old,...extra},known=new Set(Object.values(old).flat());
const fresh=[...new Set(Object.values(extra).flat().filter(v=>!known.has(v)))].sort((a,b)=>a.length-b.length||a.localeCompare(b));
if(fresh.length!==147||Object.keys(parts).length!==700)throw Error("factor scope");
function checkArithmetic(){
 const f=setup(parts,new Set(Object.values(parts).flat())),oldRows=require("../inverse-700/arithmetic.json").orders;
 const rows=oldRows.filter(r=>!r.complete).map(r=>order(r.d,f(r.d)));
 if(rows.length!==34||rows.some(x=>!x.complete||x.hits.some(v=>!v.prime&&v.passes))||JSON.stringify(rows)!==JSON.stringify(require("./additional-orders.json")))throw Error("additional order replay");
 console.log(JSON.stringify({additionalOrders:rows.length,first:rows[0].d,last:rows.at(-1).d,totalOrders:700,newTerminalPrimeCandidates:fresh.length}));
}
const [mode,raw]=process.argv.slice(2);
if(mode==="arithmetic")checkArithmetic();
else{
 const shard=Number(raw);if(!Number.isInteger(shard)||shard<0||shard>=2)throw Error("shard");
 const ns=fresh.filter((_,i)=>i%2===shard);
 if(mode==="generate"){
  if(!ns.every(n=>/^[1-9][0-9]*$/.test(n)))throw Error("integer syntax");
  const src=["default(parisizemax,2000000000);","verify(ns) = {my(c); for(i=1,#ns, if(!isprime(ns[i]),error(\"composite\",ns[i])); c=primecert(ns[i]);if(!primecertisvalid(c),error(\"bad certificate\",ns[i]));print(\"CERT \",ns[i],\" \",c));print(\"DONE \",#ns);};","verify(["+ns.join(",")+"]);","quit;"];
  fs.writeFileSync("complete.gp",src.join("\n")+"\n");
 }else if(mode==="verify-log"){
  const lines=fs.readFileSync("complete.log","utf8").split(/\r?\n/);
  const got=lines.filter(x=>x.startsWith("CERT ")).map(x=>x.split(" ")[1]);
  if(JSON.stringify(got)!==JSON.stringify(ns)||!lines.includes("DONE "+ns.length))throw Error("prime certificate completeness");
  console.log("All "+ns.length+" supplementary prime certificates verified");
 }else throw Error("mode");
}
