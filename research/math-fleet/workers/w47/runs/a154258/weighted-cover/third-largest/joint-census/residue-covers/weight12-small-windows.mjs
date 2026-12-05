#!/usr/bin/env node
import fs from "node:fs";
import {fileURLToPath} from "node:url";
import path from "node:path";
import {directCases,allParts} from "./make-weight11-period-quotas.mjs";
import {coverColumns} from "./sparse-column-cover.mjs";

function makeModels(raw, quota, basis, extras) {
  const primes = new Set([...Object.keys(basis.prime_certificates),...Object.keys(extras.additional_certificates)]);
  for (const a of Object.values(extras.group_factors)) for (const p of a) primes.add(p);
  for (const x of basis.groups) for (const b of x.blocks) {
    if (b.proof==="pocklington" || b.proof==="prime-by-lower-bound") primes.add(b.part);
  }
  const candidates = [...primes].map(BigInt);
  const parts = quota.groups.map(g=>{
    let remaining=BigInt(raw.pieces[g.period]);
    const ps = [...new Set([...g.factors.map(BigInt),...(g.remaining_prime?[BigInt(g.remaining_prime)]:[]),...candidates])];
    const known=[];
    for(const p of ps) {
      if(remaining%p!==0n)continue;
      known.push(String(p));while(remaining%p===0n)remaining/=p;
    }
    const bound=BigInt(g.cutoff)+1n;
    if(remaining>1n && remaining<bound)throw Error("trial lower bound contradicts exact residual");
    if(remaining>1n && remaining<bound*bound){known.push(String(remaining));remaining=1n;}
    let free=0;for(let r=remaining;r>=bound;r/=bound)free++;
    return {true_period:g.period,primes:known,free,min_bound:g.cutoff,residual_bits:remaining.toString(2).length};
  });
  const cases={};
  for(const [m,row] of Object.entries(quota.cases)) {
    const ps=new Set(raw.cases[m].ps.map(String));let free=0,min_bound=null;
    for(const i of row.groups) {
      const p=parts[i];
      for(const x of p.primes)ps.add(x);
      free+=p.free;if(p.free>0)min_bound=Math.min(min_bound??Infinity,p.min_bound);
    }
    cases[m]={ps:[...ps].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),free,min_bound};
  }
  return {parts,cases};
}

function boundedSample(parity, ceiling) {
  const F=[0n,1n];for(let i=2;i<=110;i++)F.push(F[i-1]+F[i-2]);
  const Z=new Set(),cap=ceiling===null?null:BigInt(ceiling);
  for(let s=2;s<=110;s++)for(let t=2;t<=110;t++) {
    if(F[s]%2n===0n&&F[t]%2n===0n)continue;
    const v=F[s]+F[t]*F[t];if(Number(v%2n)===parity||cap!==null&&v>cap)continue;
    Z.add(v);
  }
  return [...Z];
}

function checkUnitWindow(m,parity,model,maxNodes=150) {
  const V=boundedSample(parity,model.min_bound);
  const columns=model.ps.map(key=>{
    const p=BigInt(key),labels=new Map;
    const entries=Uint16Array.from(V,v=>{const r=v%p;if(!labels.has(r))labels.set(r,labels.size);return labels.get(r)});
    return {entries,width:labels.size};
  });
  let answer;
  try { answer=coverColumns(V.length,columns,model.free,{rounds:16,smallcap:2,pivot:"peak",maxNodes}); }
  catch(e){if(!String(e).includes("bound="))throw e;answer={feasible:null,limit:String(e).split("Error: ").pop()};}
  return {M:Number(m),parity,samples:V.length,min_unknown_prime_exceeds:model.min_bound,explicit_primes:model.ps.length,
          single_marks:model.free,search_limit:maxNodes,...answer};
}

export {makeModels,boundedSample,checkUnitWindow};
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),"utf8"));
if(process.argv[1] && path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const cases=directCases(12,read("trial-hints.json")).cases,raw={cases,...allParts(cases)};
 const models=makeModels(raw,read("weight12-period-quotas.json"),read("weight11-residue-partitions.json"),read("weight11-extra-prime-factors.json")).cases;
 const keys=Object.keys(models).map(Number).sort((a,b)=>a-b);
 const first=Number(process.argv[2]??0),end=Number(process.argv[3]??2*keys.length);
 if(!Number.isInteger(first)||!Number.isInteger(end)||first<0||end<=first||end>2*keys.length)throw Error("Invalid half-open sector range");
 const out=[];
 for(let i=first;i<end;i++){const m=keys[Math.floor(i/2)];out.push(checkUnitWindow(m,i%2,models[m],150));}
 console.log(JSON.stringify({first,end,excluded:out.filter(r=>r.feasible===false).length,cases:out}));
}
