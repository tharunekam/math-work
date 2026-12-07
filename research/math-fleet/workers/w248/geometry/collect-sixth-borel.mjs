import fs from "node:fs";
import path from "node:path";
import os from "node:os";
import {fileURLToPath} from "node:url";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";
import {sixth} from "./borel-chart-kernel.mjs";

const here=path.dirname(fileURLToPath(import.meta.url)),source=path.resolve(here,"../enumeration/row-fiber"),options=Object.fromEntries(process.argv.slice(2).map(v=>v.replace(/^--/,"").split("=")));
const [index,count]=(options.bucket??"0/1").split("/").map(Number),binary=options.cpp,result=options.output??path.join(os.tmpdir(),"w248-sixth-"+index+".jsonl");
assert(Number.isInteger(index)&&Number.isInteger(count)&&index>=0&&index<count);
const base=JSON.parse(fs.readFileSync(path.join(here,"borel-census/sixth-parabolic-base.json"),"utf8")).rows;
const cells=["signed-sphere-polynomials-1025-1105.csv","signed-sphere-polynomials-1106-1200.csv"].flatMap(f=>fs.readFileSync(path.join(source,f),"utf8").trim().split("\n").slice(1).map(l=>l.split(",").map(Number)));
fs.writeFileSync(result,"");let accepted=0,total=0,queries=0;
for(let i=index;i<cells.length;i+=count){
 const [n,...H]=cells[i],D=H.length-1;assert.deepEqual([base[i][0],base[i][1],base[i][3],base[i][4]],[n,D,H[D-5],H[D-6]]);
 const upper=H[D-5],actual=H[D-6];let q;
 if(base[i][2]>=upper)q={n,depth:D-6,method:"authenticated parabolic propagation",sum:base[i][2],threshold:upper};
 else if(binary)q={...JSON.parse(execFileSync(binary,[String(n),String(D),String(upper),"all"],{encoding:"utf8",maxBuffer:4*1024*1024})),method:"Borel chart"};
 else q={...sixth(n,D,upper,undefined,true),method:"Borel chart"};
 assert(q.sum<=actual);const pass=q.sum>=upper;accepted+=Number(pass);total++;queries+=q.charts?.length??0;
 fs.appendFileSync(result,JSON.stringify({...q,actual,pass})+"\n");
 console.log(JSON.stringify([n,q.method,q.sum,upper,pass]));
}
console.log(JSON.stringify({accepted,total,queries,result}));assert.equal(accepted,total);
