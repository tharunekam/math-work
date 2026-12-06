#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {directCases,allParts} from "./make-weight11-period-quotas.mjs";
import {makeModels} from "./weight12-small-windows.mjs";
import {coverColumns} from "./sparse-column-cover.mjs";
const read=name=>JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));
const digest=value=>createHash("sha256").update(value).digest("hex");
function fastGCD(a,b){if(a<0n)a=-a;if(b<0n)b=-b;if(a<b)[a,b]=[b,a];let sh=BigInt(Math.max(0,a.toString(2).length-50));while(b){if(!sh){while(b)[a,b]=[b,a%b];return a;}let h=a>>sh;while(h<8589934592n&&sh){sh-=sh>=16n?16n:sh;h=a>>sh;}if(!sh)continue;let x=Number(h),y=Number(b>>sh),A=1,B=0,C=0,D=1,k=0;while(y>=8192){const q=Math.floor(x/y);if(!q||Math.max(Math.abs(A-q*C),Math.abs(B-q*D))>=2097152)break;[x,y]=[y,x-q*y];[A,B,C,D]=[C,D,A-q*C,B-q*D];k++;}if(k<2){[a,b]=[b,a%b];continue;}let u=BigInt(A)*a+BigInt(B)*b,v=BigInt(C)*a+BigInt(D)*b;if(u<0n)u=-u;if(v<0n)v=-v;if(u<v)[u,v]=[v,u];if(u>=a||v>=b)[a,b]=[b,a%b];else[a,b]=[u,v];}return a;}


function rectangle(parity,smax,tmax){const F=[0n,1n];for(let i=2;i<=Math.max(smax,tmax);i++)F.push(F[i-1]+F[i-2]);let set=new Set;for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){if(F[s]%2n===0n&&F[t]%2n===0n)continue;const v=F[s]+F[t]**2n;if(Number(v%2n)!==parity)set.add(v)}return [...set].sort((a,b)=>a<b?-1:1);}
function productChunk(items){while(items.length>1){const next=[];for(let i=0;i<items.length;i+=2)next.push(i+1<items.length?items[i]*items[i+1]:items[i]);items=next;}return items[0]??1n}
function windowSupport(R,p,s,t){const V=rectangle(p,s,t);let value=1n,chunk=[],short=1n,steps=0,n=0;
function flush(){if(n){chunk.push(short);short=1n;n=0}if(chunk.length){value=value*productChunk(chunk)%R;chunk=[];}}
for(let j=1;j<V.length;j++)for(let i=0;i<j;i++){short*=V[j]-V[i];steps++;if(++n===32){chunk.push(short);short=1n;n=0;}if(chunk.length===1024)flush();}flush();const G=fastGCD(R,value);let U=R;while(true){const g=fastGCD(U,G);if(g===1n)break;U/=g;}
return{parity:p,smax:s,tmax:t,rows:V.length,pairs:steps,largest:String(V.at(-1)),support:String(R/U),free_bits:U.toString(2).length,discriminant_residue:String(value),joint_bits:R.toString(2).length};}

function checkRows(m,parity,model,V,maxNodes=150) {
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


export {rectangle,checkRows};
if (process.argv[1] && path.resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  const [mode,pText,sText,tText,...options]=process.argv.slice(2);
  const [p,s,t]=[pText,sText,tText].map(Number);
  if(![0,1].includes(p)||!Number.isInteger(s)||!Number.isInteger(t)||s<2||t<2)throw Error("Expected parity and rectangle");
  const manifest=read("weight12-unknown-support/manifest.json");
  const rawGroups=manifest.parts.flatMap(k=>read("weight12-unknown-support/"+k.path));
  const joint=rawGroups.reduce((r,g)=>r*BigInt(g.residual),1n);
  if(rawGroups.length!==586||digest(String(joint))!=="03e5267fbb0f8863771460973c491fcedc58d8d2663aad93f28eb7ae4db49f99")throw Error("residual mismatch");
  if(mode==="support"){
   const {discriminant_residue,...result}=windowSupport(joint,p,s,t);
   result.discriminant_decimal_sha256=digest(discriminant_residue);
   result.discriminant_decimal_digits=discriminant_residue.length;
   console.log(JSON.stringify(result));
  }else if(mode==="scan"){
   const r=read("weight12-small-windows/support-"+p+"-"+s+"-"+t+".json");
   if(r.parity!==p||r.smax!==s||r.tmax!==t||r.support!=="1"||r.joint_bits!==3666267)throw Error("window needs an explicit collision partition");
   const cases=directCases(12,read("trial-hints.json")).cases,raw={cases,...allParts(cases)};
   const model=makeModels(raw,read("weight12-period-quotas.json"),read("weight11-residue-partitions.json"),read("weight11-extra-prime-factors.json")).cases;
   const keys=Object.keys(model).map(Number).sort((a,b)=>a-b),V=rectangle(p,s,t);
   if(V.length!==r.rows||V.length*(V.length-1)/2!==r.pairs||String(V.at(-1))!==r.largest)throw Error("window identity");
   const [first,end,cap]=options.map(Number);
   if(options.length!==3||![first,end,cap].every(Number.isInteger)||first<0||first>=end||end>keys.length||cap<1)throw Error("expected conductor range and positive search limit");
   const out=keys.slice(first,end).map(m=>checkRows(m,p,model[m],V,cap));
   console.log(JSON.stringify({p,s,t,first,end,cap,excluded:out.filter(row=>row.feasible===false).length,rows:out}));
  }else throw Error("Expected support or scan");
}
