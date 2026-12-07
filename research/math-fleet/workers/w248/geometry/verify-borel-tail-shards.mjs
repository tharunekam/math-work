import assert from "node:assert/strict";
import fs from "node:fs";import os from "node:os";import path from "node:path";import {execFileSync} from "node:child_process";
import {exactSpectrum} from "./exact-borel-spectrum.mjs";
import {combine} from "./merge-borel-tail-shards.mjs";
function histogram(n){
 const mod=v=>(v%n+n)%n, id=(a,b,c,d)=>((a*n+b)*n+c)*n+d,seen=new Uint8Array(n**4);
 const root=id(1,0,0,1);seen[root]=1;let front=[root],H=[];
 while(front.length){H.push(front.length);const next=[];
  for(let z of front){const d=z%n;z=(z-d)/n;const c=z%n;z=(z-c)/n;const b=z%n,a=(z-b)/n;
   const v=[id(a,mod(a+b),c,mod(c+d)),id(a,mod(b-a),c,mod(d-c)),id(b,mod(-a),d,mod(-c)),id(mod(-b),a,mod(-d),c)];
   for(const t of v)if(!seen[t]){seen[t]=1;next.push(t);}
  }front=next;
 }return H;
}

const temporary=fs.mkdtempSync(path.join(os.tmpdir(),"w248-integral-shards-"));let tested=0;
for(const [n,M,K] of [[8,4,3],[15,6,5],[16,7,4],[23,7,4],[32,9,5],[37,9,4]]){
 const files=[];for(let i=0;i<K;i++){const base=path.join(temporary,"shard-"+i);files.push(base+".json");
  fs.writeFileSync(base+".json",execFileSync("./shard",[n,M,i,K,base+".bin"].map(String)));
 }
 const combined=combine(temporary,files);assert.deepEqual(combined,exactSpectrum(n,M));assert.deepEqual(combined.signed,histogram(n));tested++;
}
fs.rmSync(temporary,{recursive:true});console.log(JSON.stringify({smallNativeReconstructions:tested}));
