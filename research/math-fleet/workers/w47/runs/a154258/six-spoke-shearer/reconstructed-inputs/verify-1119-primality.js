"use strict";
const fs=require("node:fs"),path=require("node:path");
const {auditOrders,mobiusLucas}=require("./verify-1119-partial-orders.js");
const {auditDiagonal}=require("./verify-diagonal-witnesses.js");
const {auditNormal}=require("./normal-gaussian-certificates.js");
const {jointResidueCensus}=require("./joint-cyclotomic-census.js");
const {auditStreaming}=require("./audit-streaming-crt.js");
const {window}=require("./lenstra-class-divisors.js");
const {auditCoset}=require("./independent-lenstra-norm-audit.js");
const read=(name)=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
const same=(a,b,what)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(what);};
function verify(){
 const meta=read("1119-partial-orders.json"),N=BigInt(meta.cofactor),plan=read("1119-scaled-lenstra-plan-and-exclusion.json");
 if(meta.index!==6409||meta.known_factor!==192271||mobiusLucas([13,17,29])!==192271n*N)throw Error("primitive layer");
 for(let i=2;i*i<=192271;i++)if(192271%i===0)throw Error("small prime");
 auditOrders(N,meta.orders);
 const rows=[];
 for(const d of plan.constraints.base_degrees){const {ext,joint}=read("1119-synchronized-degree-"+d+".json");
  auditDiagonal(N,ext,joint);rows.push(joint);}
 const normal=(file,need)=>{const {certificate,audit}=read(file);
  if(need){same(certificate.auxiliary_primes,need.markers.slice().sort((a,b)=>a-b),"marker set");if(certificate.degree!==need.degree||certificate.conductor!==need.conductor)throw Error("normal degree");}
  same(auditNormal(N,certificate),audit,"direct normal period identity");rows.push(certificate);
 };
 for(const d of plan.constraints.previous_normal_degrees)normal("1119-normal-degree-"+d+".json");
 for(const need of plan.constraints.new_degree_plan)normal("1119-cap-three-normal-degree-"+need.degree+".json",need);
 const cc=jointResidueCensus(N,meta.orders,rows),tree=auditStreaming(N,meta.orders,rows,cc);
 const {modulus,period,cosets,classes}=plan.candidate_census,M=BigInt(modulus);
 same([cc.modulus,cc.period,cc.coset_representatives,cc.classes],[modulus,period,cosets,classes],"candidate classes");
 if(cc.primitive_cap!==3||tree.classes!==257040||M**3n<=N||N%M===0n)throw Error("Lenstra preconditions");
 let primary=0,independent=0,reached=0;
 for(let i=0;i<cosets.length;i++){
  const r=read("1119-lenstra-coset-"+i+".json"),v=window(N,M,cosets,period,i*period,(i+1)*period);
  for(const [key,item] of Object.entries(v))same(item,r[key],"scaled Lenstra "+key);
  if(r.modulus!==modulus||r.coset_representative!==cosets[i]||v.hits||v.factors.length)throw Error("scaled exclusions");
  const double=auditCoset(N,M,cosets[i],period);
  same(double,read("1119-independent-lenstra-"+i+".json"),"independent optimal-scale exclusions");
  if(double.near!==0)throw Error("possible divisor");
  reached+=double.classes;primary+=v.steps;independent+=double.checks;
 }
 if(reached!==257040||primary!==95831632||independent!==191663264)throw Error("incomplete census");
 return {index:6409,known_factor:192271,cofactor:meta.cofactor,cofactor_digits:meta.cofactor.length,
  result:"prime",modes:rows.length,modulus_digits:modulus.length,classes:reached,paired_lattice_states:primary,independent_lattice_states:independent,distinct_primitive_prime_factors:2};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={verify};
