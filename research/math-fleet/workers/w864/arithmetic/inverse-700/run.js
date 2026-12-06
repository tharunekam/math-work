"use strict";
const fs=require("node:fs");
const {setup,order,cofactor}=require("./verify");
const parts=require("./components.json");
const primes=[...new Set(Object.values(parts).flat())].sort((a,b)=>a.length-b.length||a.localeCompare(b));
const [mode,raw]=process.argv.slice(2);
if(mode==="arithmetic"){
  const fact=setup(parts,new Set(primes));
  const orders=[],cofactors=[];
  for(let d=1;d<=700;d++){orders.push(order(d,fact(d)));cofactors.push(cofactor(d+1,fact));}
  const expected=require("./arithmetic.json");
  if(JSON.stringify({orders,cofactors})!==JSON.stringify(expected))throw Error("receipt mismatch");
  if(orders.some(o=>o.hits?.some(h=>h.passes&&!h.prime))||cofactors.some(t=>t.hits?.some(h=>h.passes)))throw Error("candidate requires followup");
  console.log(JSON.stringify({orders:orders.filter(o=>o.complete).length,cofactors:cofactors.filter(t=>t.complete).length,terminalPrimeCandidates:primes.length}));
}else{
  const index=Number(raw);if(!Number.isInteger(index)||index<0||index>=8)throw Error("shard");
  const chunk=primes.filter((_,i)=>i%8===index);
  if(mode==="generate"){
    if(!chunk.every(x=>/^[1-9][0-9]*$/.test(x)))throw Error("noninteger input");
    const code=[
      "default(parisizemax, 2000000000);",
      "checkall(ns) = {my(c); for(i=1,#ns, if(!isprime(ns[i]),error(\"composite factor\",ns[i])); c=primecert(ns[i]); if(!primecertisvalid(c),error(\"invalid certificate\",ns[i])); print(\"CERT \",ns[i],\" \",c)); print(\"DONE \",#ns);};",
      "checkall(["+chunk.join(",")+"]);","quit;"
    ];fs.writeFileSync("inverse-primes.gp",code.join("\n")+"\n");
  }else if(mode==="verify-log"){
    const t=fs.readFileSync("inverse-primes.log","utf8").split(/\r?\n/);
    const found=t.filter(x=>x.startsWith("CERT ")).map(x=>x.split(" ")[1]);
    if(JSON.stringify(found)!==JSON.stringify(chunk)||!t.includes("DONE "+chunk.length))throw Error("incomplete primality checks");
    console.log("Verified PARI certificate stream for "+chunk.length+" factors, shard "+index);
  }else throw Error("mode");
}
