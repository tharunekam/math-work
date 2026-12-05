#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
const directory=path.dirname(fileURLToPath(import.meta.url));
const weight=11,limit=2*3**(weight-1);
const spf=new Uint32Array(limit+1),allowed=new Uint8Array(limit+1);
for(let d=2;d<=limit;d++)if(!spf[d]){
    for(let n=d;n<=limit;n+=d)if(!spf[n])spf[n]=d;
}
let eligible=0;
for(let d=1;d<=limit;d++){
    let w=d%2;
    for(let n=d;n>1;){
        const p=spf[n];n/=p;w+=p===2?1:(p-1)/2;
    }
    if(w<=weight){allowed[d]=1;eligible++;}
}
const maximal=[];
for(let d=1;d<=limit;d++)if(allowed[d]){
    let hasMultiple=false;
    for(let n=2*d;n<=limit;n+=d)if(allowed[n]){hasMultiple=true;break;}
    if(!hasMultiple)maximal.push(d);
}
const qr=JSON.parse(fs.readFileSync(path.join(directory,"weight11-period-quotas.json"),"utf8"));
const observed=Object.keys(qr.cases).map(Number).sort((a,b)=>a-b);
if(JSON.stringify(observed)!==JSON.stringify(maximal))throw Error("conductor catalogue differs");
console.log(JSON.stringify({weight,limit,eligible,maximal:maximal.length,largest:maximal.at(-1)}));