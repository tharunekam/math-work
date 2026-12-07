import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {fileURLToPath} from "node:url";
import {fullProfile} from "./full-profile.mjs";
const here=path.dirname(fileURLToPath(import.meta.url)),opts=Object.fromEntries(process.argv.slice(2).map(x=>x.replace(/^--/,"").split("=")));
const [idx,num]=(opts.bucket??"0/1").split("/").map(Number);assert(idx>=0&&idx<num);
const source=path.resolve(here,"../enumeration/row-fiber"),out=opts.output??path.join(os.tmpdir(),"w248-full-profiles-"+idx+".jsonl");
const sixth=JSON.parse(fs.readFileSync(path.join(here,"borel-census/all-176-sixth.json"),"utf8"));
const all=["signed-sphere-polynomials-1025-1105.csv","signed-sphere-polynomials-1106-1200.csv"].flatMap(f=>fs.readFileSync(path.join(source,f),"utf8").trim().split("\n").slice(1).map(l=>l.split(",").map(Number)));
let checked=0,ranks=0,queries=0;
fs.writeFileSync(out,"");
for(let i=idx;i<all.length;i+=num){
 const [n,...H]=all[i];if(opts.n!==undefined&&n!==Number(opts.n))continue;
 const D=H.length-1,outer=6,q6=sixth.rows[i];
 assert.equal(q6[0],n);assert.equal(q6[6],H[D-6]);assert.equal(q6[5],H[D-5]);assert(q6[4]>=q6[5]);
 let r;if(opts.cpp){
  const z=spawnSync(opts.cpp,[n,outer].map(String),{input:H.join(","),encoding:"utf8",maxBuffer:16*1024*1024});
  if(z.status!==0)throw Error(z.stderr||"solver exit "+z.status);
  r=JSON.parse(z.stdout);
 }else r=fullProfile(n,H,outer);
 assert.equal(r.n,n);assert.equal(r.D,D);const mode=H.indexOf(Math.max(...H));assert.equal(r.mode,mode);
 for(let j=1;j<=r.initial;j++){
  const thresh=Math.max(j<=mode?H[j-1]:0,j>=mode&&j<D-outer?H[j+1]:0);
  assert.equal(r.need[j],thresh);assert(r.lower[j]>=thresh&&r.lower[j]<=H[j]);
 }
 const totals=r.pure.slice();for(const [a,c,cut,orbit,pairs,hist] of r.charts){
  assert(orbit===1||orbit===2);assert(hist.length===cut+1&&pairs>=0);
  for(let j=0;j<hist.length;j++)totals[j]+=2*orbit*hist[j];
 }
 assert.deepEqual(totals,r.lower);
 fs.appendFileSync(out,JSON.stringify(r)+"\n");checked++;ranks+=D;queries+=r.charts.length;
 console.log(JSON.stringify([n,D,mode,r.charts.length,r.lower[mode],r.need[mode]]));
}
if(opts.n!==undefined)assert.equal(checked,1);
console.log(JSON.stringify({checked,ranks,queries}));
