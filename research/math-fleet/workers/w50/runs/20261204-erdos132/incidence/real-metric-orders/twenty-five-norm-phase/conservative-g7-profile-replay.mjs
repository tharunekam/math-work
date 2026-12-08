// Differential replay of the unrestricted-size-bound correction. Node.js; run in this directory.
import {spawnSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const first=Number(process.argv[2]||24),last=Number(process.argv[3]||first);
const scratch=mkdtempSync(join(tmpdir(),"erdos132-eight-bound-"));
function run(file,...args){
 const p=spawnSync(process.execPath,[file,...args.map(String)],{encoding:"utf8",maxBuffer:256*1024*1024});
 if(p.status!==0)throw Error(file+": "+p.stderr);return p.stdout;
}
function temp(name,source){const path=join(scratch,name);writeFileSync(path,source);return path;}
try{
 for(let t=first;t<=last;t++){
  function filtered(flag){const raw=run("inner-diameter-cover.mjs","--profiles",t,t,flag);
   return run("filter-triangle-support-profiles.mjs",temp("raw",raw),flag).split(/\r?\n/).filter(x=>x.startsWith("profile "));}
  const safe=filtered("--g7"),legacy=new Set(filtered("--g8"));
  const s=line=>Number(line.split(" ")[2]),low=safe.filter(l=>s(l)===3||s(l)===5);
  const lows=JSON.parse(run("low-support-cross-spectra.mjs",temp("low",low.join("\n")),40000));
  const shapes=new Map();for(const z of lows){if(z.samples.length!==z.unresolved)throw Error("missing low-support rows");
   for(const {weights} of z.samples){const w=weights.slice().sort((a,b)=>a-b);shapes.set(w.join(","),w);}
  }
  const kept=[...shapes.values()].map(w=>residual(w,"g7")).filter(m=>m.possible);
  const extra=safe.filter(l=>s(l)>=6&&!legacy.has(l));
  if(extra.some(l=>Math.max(...l.split(" ")[3].split(",").map(Number))<20))throw Error("new non-heavy high profile needs independent grade");
  const banks=run("outside-pin-bank-caps.mjs",temp("extra",extra.join("\n")));
  const heavy=JSON.parse(run("outside-pin-product.mjs",temp("banks",banks)));
  console.log(JSON.stringify({t,low:lows.map(x=>({s:x.s,checked:x.checked,residual:x.unresolved})),remainingLow:kept.map(r=>({w:r.shape,k:r.labels.filter(z=>z.possible).map(z=>z.k)})),newHighProfiles:extra.length,heavy},null,2));
 }
}finally{rmSync(scratch,{recursive:true,force:true});}
