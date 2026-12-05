#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
function orderedGrid(p){const F=[0n,1n];for(let i=2;i<=320;i++)F.push(F[i-1]+F[i-2]);const seen=new Set,old=[],extra=[];
 function append(smax,tmax,dst){for(let s=2;s<=smax;s++)for(let t=2;t<=tmax;t++){const parity=Number(F[s]%2n+F[t]%2n);if(!parity||parity%2===p)continue;const v=F[s]+F[t]**2n;if(!seen.has(v)){seen.add(v);dst.push(v);}}}
 append(214,108,old);append(320,164,extra);let state=(714309+17*p)>>>0;
 for(let i=extra.length-1;i>0;i--){state=(Math.imul(1664525,state)+1013904223)>>>0;let j=state%(i+1);[extra[i],extra[j]]=[extra[j],extra[i]];}
 return {V:old.concat(extra),old:old.length};}


function gcd(a,b) {
    if (b<0n) b=-b;
    while (b) [a,b]=[b,a%b];
    return a;
}
function productAgainst(value, previous, modulus) {
    let result=1n, block=1n, size=0;
    for (const prior of previous) {
        block*=value-prior;
        if (++size===6) {
            result=result*(block%modulus)%modulus;
            block=1n;
            size=0;
        }
    }
    return size ? result*(block%modulus)%modulus : result;
}
const directory=path.dirname(fileURLToPath(import.meta.url));
const files=JSON.parse(fs.readFileSync(path.join(directory,"weight11-extended-covers.json"),"utf8"));
for (const w of files.windows.filter(a=>a.prefix>4608)) {
    const raw=orderedGrid(w.parity).V;
    const modulus=BigInt(w.collision), accepted=[], rejected=[];
    let candidatePairs=0, retainedProduct=1n;
    for (let i=0;i<raw.length;i++) {
        const value=raw[i]%modulus;
        const product=productAgainst(value,accepted,modulus);
        candidatePairs+=accepted.length;
        if (gcd(modulus,product)!==1n) rejected.push(i);
        else {
            retainedProduct=retainedProduct*product%modulus;
            accepted.push(value);
        }
    }
    if (JSON.stringify(rejected)!==JSON.stringify(w.discarded)||accepted.length!==w.samples)
        throw Error("complete retained row list differs");
    retainedProduct=(retainedProduct+modulus)%modulus;
    console.log(JSON.stringify({parity:w.parity,rows:accepted.length,candidatePairs,
        retainedPairs:accepted.length*(accepted.length-1)/2,
        primitiveSupport:w.collision,retainedProduct:String(retainedProduct)}));
}
