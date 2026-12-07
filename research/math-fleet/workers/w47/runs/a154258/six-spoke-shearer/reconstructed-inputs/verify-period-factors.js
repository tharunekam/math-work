"use strict";
const fs=require("node:fs"),path=require("node:path");
const {quotientForPair,verifyCurveChain}=require("./verify-226-prime.js");
const {pairProjection}=require("./verify-two-residuals.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function loadFactorData(read,verifyCurves=true,verifyIncidence=false){
 const manifest=read("period-factor-inputs.json"), rows=read("period-factor-incidences.json"), roots=new Map();
 for(const file of manifest.certificate_files)for(const item of read(file)){
   if(roots.has(item.prime)||item.prime!==item.links[0].n)throw Error("Repeated or mismatched root");
   if(verifyCurves&&verifyCurveChain(item.links,item.leaf).root!==item.prime)throw Error("Primality verification failed");
   roots.set(item.prime,item);
 }
 const old=new Set(read("pair-incidences.json").map(z=>z.prime));
 const all=new Set([...old,...roots.keys()]);
 const factMap=new Map();
 for(const row of manifest.factorizations){
   const key=[row.support.join(","),row.m].join("/");
   const target=quotientForPair(...row.support,row.m),product=row.factors.reduce((a,v)=>a*BigInt(v),BigInt(row.unresolved??"1"));
   if(factMap.has(key)||target!==product||new Set(row.factors).size!==row.factors.length)throw Error("Invalid factorization "+key);
   factMap.set(key,row);
 }
 for(const [S,m,oldCap,cap] of manifest.applied_caps){
   const fact=factMap.get([S.join(","),m].join("/")),h=BigInt(2*m*S[0]*S[1]);
   if(fact.unresolved||fact.factors.some(s=>!all.has(s))||fact.factors.length!==cap||cap>oldCap||fact.factors.some(s=>{const p=BigInt(s);return p%h!==1n||!(p%5n===1n||p%5n===4n)}))throw Error("Unsupported improved cap");
 }
 if(roots.size!==rows.length||new Set(rows.map(r=>r.prime)).size!==rows.length)throw Error("Incidence cardinality differs");
 for(const z of rows){
   const group=factMap.get([z.support.join(","),z.mode].join("/"));
   if(!roots.has(z.prime)||!group?.factors.includes(z.prime))throw Error("Misclassified period-prime entry");
   if(verifyIncidence)for(const direct of [false,true]){
     const got=pairProjection(z.support,z.mode,z.prime,direct);
     if(JSON.stringify(got)!==JSON.stringify([z.prime,z.mode,z.full,z.partial]))throw Error("Incidence mismatch");
   }
 }
 return {rows,caps:manifest.applied_caps};
}
module.exports={loadFactorData};
if(require.main===module){const d=loadFactorData(read,true,true);console.log("Verified "+d.rows.length+" elliptic root certificates and incidence tables; "+d.caps.length+" exact pair caps.");}
