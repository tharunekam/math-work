#!/usr/bin/env node
import fs from "node:fs";
import {directCases,allParts} from "./make-weight11-period-quotas.mjs";
import {makeModels} from "./weight12-small-windows.mjs";
import {rectangle,checkRows} from "./weight12-certified-windows.mjs";
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
function euclid(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function supportedPart(n,by){let rem=n;while(true){const g=euclid(rem,by);if(g===1n)return n/rem;rem/=g;}}
function recoverClasses(V,G){
  if(G===1n)return [];
  let block=[],product=1n;const found=new Set;
  function flush(){if(euclid(product,G)!==1n){for(const x of block){const g=euclid(x,G);if(g>1n)found.add(String(g));}}block=[];product=1n;}
  for(let j=1;j<V.length;j++)for(let i=0;i<j;i++){const delta=(V[j]-V[i])%G;block.push(delta);product=product*delta%G;if(block.length===512)flush();}
  if(block.length)flush();return [...found].map(BigInt);
}
function partitionUnknown(whole,cutoff,globalSupport,types){
  const support=euclid(whole,globalSupport),freePart=whole/support,B=BigInt(cutoff)+1n;
  function allowance(value){let q=0;for(let x=value;x>=B;x/=B)q++;return q;}
  let blocks=support===1n?[]:[support];
  for(const h of types){
    const refined=[];
    for(const b of blocks){const left=supportedPart(b,h);if(left!==1n)refined.push(left);if(left!==b)refined.push(b/left);}
    blocks=refined;
  }
  const display=blocks.map(b=>{
    let c=b,seen=false;
    for(const h of types){const g=euclid(b,h);if(g===1n)continue;if(supportedPart(b,h)!==b)throw Error("mixed prime support");c=euclid(c,g);seen=true;}
    if(!seen||c===1n||b%c)throw Error("invalid collision label");
    for(const h of types)if((h%c===0n)!==(euclid(h,b)!==1n))throw Error("different equality partition");
    const copies=allowance(b);if(copies<1)throw Error("local prime lower bound");
    return {part:String(b),display:String(c),copies};
  });
  if(blocks.reduce((a,b)=>a*b,freePart)!==whole)throw Error("factor conservation");
  return {free:allowance(freePart),display};
}
function reassignModels(quota,models,rem,G,types){
  const partitions=models.parts.map(g=>{
    if(!Object.hasOwn(rem,g.true_period))return {free:0,display:[]};
    return partitionUnknown(BigInt(rem[g.true_period]),g.min_bound,G,types);
  });
  const cases={};
  for(const [m,conductor] of Object.entries(quota.cases)){
    let free=0;const ps=[...models.cases[m].ps];
    for(const i of conductor.groups){const r=partitions[i];free+=r.free;for(const b of r.display)for(let j=0;j<b.copies;j++)ps.push(b.display);}
    cases[m]={ps,free,min_bound:models.cases[m].min_bound};
  }
  return {cases,partitions};
}
function checkPrimes(certs) {
 const complete=new Set(),active=new Set();function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function pow(a,n,m){let b=1n;while(n){if(n&1n)b=b*a%m;a=a*a%m;n>>=1n;}return b;}
 function test(key){if(complete.has(key))return;if(active.has(key))throw Error("cyclic certificate");active.add(key);const N=BigInt(key),r=certs[key];if(!r||N<2n)throw Error("missing certificate "+key);
 if(r.small){if(N>100000000n)throw Error("trial limit");for(let q=2n;q*q<=N;q++)if(N%q===0n)throw Error("composite");}
 else{let F=1n,seen=new Set;for(const [ps,exp,as]of r.factors){if(seen.has(ps)||exp<1||!Number.isSafeInteger(exp))throw Error("bad multiplicity");seen.add(ps);test(ps);const p=BigInt(ps),a=BigInt(as);if((N-1n)%p||pow(a,N-1n,N)!==1n||gcd(pow(a,(N-1n)/p,N)-1n,N)!==1n)throw Error("invalid Pocklington evidence");F*=p**BigInt(exp);}if((N-1n)%F||F*F<=N)throw Error("insufficient Pocklington product");}
 active.delete(key);complete.add(key);}
 for(let k of Object.keys(certs))test(k);return{prime_certificates:complete.size,max_bits:Math.max(...[...complete].map(p=>BigInt(p).toString(2).length))};
}

const [mode,P,S,T,...extra]=process.argv.slice(2);
const [p,s,t]=[P,S,T].map(Number);
if(![0,1].includes(p)||s<2||t<2||![s,t].every(Number.isInteger))throw Error("Bad rectangle");
const support=read("weight12-small-windows/support-"+p+"-"+s+"-"+t+".json");
if(support.parity!==p||support.smax!==s||support.tmax!==t||support.joint_bits!==3666267)throw Error("support receipt disagrees");
const V=rectangle(p,s,t),G=BigInt(support.support);
if(V.length!==support.rows||V.length*(V.length-1)/2!==support.pairs||String(V.at(-1))!==support.largest)throw Error("wrong grid");
const manifest=read("weight12-unknown-support/manifest.json");
const rem=Object.fromEntries(manifest.parts.flatMap(r=>read("weight12-unknown-support/"+r.path)).map(r=>[r.period,r.residual]));
const prim=read("weight11-residue-partitions.json"),ext=read("weight11-extra-prime-factors.json"),quota=read("weight12-period-quotas.json");
const cases=directCases(12,read("trial-hints.json")).cases,raw={cases,...allParts(cases)};
const base=makeModels(raw,quota,prim,ext);
for(const z of base.parts){let n=BigInt(raw.pieces[z.true_period]);for(const p of z.primes){const q=BigInt(p);if(n%q!==0n)throw Error("absent certified prime");while(n%q===0n)n/=q;}if(String(n)!==(rem[z.true_period]??"1"))throw Error("incorrect unfactored residual");}
if(mode==="partition"){
 const types=recoverClasses(V,G),{partitions}=reassignModels(quota,base,rem,G,types);
 const groups=partitions.map((a,i)=>({period:quota.groups[i].period,...a})).filter(a=>a.display.length);
 console.log(JSON.stringify({p,s,t,rows:V.length,support:support.support,types:types.map(String).sort(),groups}));
}else if(mode==="scan"){
 const saved=read("weight12-small-windows/partition-"+p+"-"+s+"-"+t+".json");
 if(saved.rows!==V.length||saved.support!==support.support)throw Error("partition source");
 const {cases:models,partitions}=reassignModels(quota,base,rem,G,saved.types.map(BigInt));
 const groups=partitions.map((a,i)=>({period:quota.groups[i].period,...a})).filter(a=>a.display.length);
 if(JSON.stringify(groups)!==JSON.stringify(saved.groups))throw Error("incorrect displayed columns");
 const [first,end,cap]=extra.slice(0,3).map(Number),files=extra.slice(3);
 const proved=new Set,certs={...prim.prime_certificates,...ext.additional_certificates};
 for(const file of files){const v=read(file);Object.assign(certs,v.certificates);for(const p of Object.values(v.group_factors).flat())proved.add(p);}
 checkPrimes(certs);for(const p of proved)if(!certs[p])throw Error("unproven prime display");
 const keys=Object.keys(models).map(Number).sort((a,b)=>a-b),out=[];
 if(![first,end,cap].every(Number.isInteger)||first<0||end<=first||end>keys.length||cap<1)throw Error("invalid range or node limit");
 for(let i=first;i<end;i++){const m=keys[i],model=models[m],seen=new Set;
  const ps=model.ps.filter(x=>{if(!proved.has(x))return true;if(seen.has(x))return false;seen.add(x);return true;});
  out.push(checkRows(m,p,{...model,ps},V,cap));
 }
 console.log(JSON.stringify({p,s,t,first,end,cap,excluded:out.filter(x=>x.feasible===false).length,rows:out}));
}else throw Error("expected partition or scan");
