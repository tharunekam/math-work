// Run from this directory against the same source snapshot.
import {execFileSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const dir=mkdtempSync(join(tmpdir(),"erdos132-33-"));
const run=(name,...args)=>execFileSync(process.execPath,[name,...args.map(String)],{encoding:"utf8",maxBuffer:256*1024*1024});
const file=(name,data)=>{const path=join(dir,name);writeFileSync(path,data);return path;};
try{
 const raw=file("raw",run("inner-diameter-cover.mjs","--profiles",33,33,"--g8"));
 const profiles=run("filter-triangle-support-profiles.mjs",raw,"--g8").trim().split(/\r?\n/);
 const parsed=profiles.map(l=>{const [_,t,s,w]=l.split(" ");return {s:Number(s),w:w.split(",").map(Number)};});
 const lowfile=file("small",profiles.filter((_,i)=>[3,5].includes(parsed[i].s)).join("\n"));
 const low=JSON.parse(run("low-support-cross-spectra.mjs",lowfile,10000)),shapes=new Map();
 for(const z of low){if(z.unresolved!==z.samples.length)throw Error("missing low samples");for(const sample of z.samples){const w=[...sample.weights].sort((a,b)=>a-b);shapes.set(w.join(","),w);}}
 const remainingLow=[...shapes.values()].filter(w=>residual(w,true).possible).map(w=>w.join(",")).sort();
 if(JSON.stringify(remainingLow)!==JSON.stringify(["1,16,19","1,17,18","12,12,12","2,15,19","2,16,18","2,17,17","3,14,19","3,15,18","3,6,27","3,8,25","4,5,27","4,7,25","4,8,24","5,6,25","5,7,24","6,6,24"]))throw Error("low profile census changed");
 const bank=file("caps",run("outside-pin-bank-caps.mjs",file("all",profiles.join("\n"))));
 const heavy=JSON.parse(run("outside-pin-product.mjs",bank)),heavySummary={};
 for(const z of heavy){const a=(heavySummary[z.s]??=[0,0,0]);a[0]++;a[1]+=z.checked;a[2]+=z.surviving;if(z.surviving)throw Error("unhandled heavy placement");}
 const dense=[],intermediate=[];for(const x of parsed.filter(o=>o.s>=6&&o.w.at(-1)<20)){
  if(x.w.at(-1)!==4){intermediate.push(x);continue;}
  const z=JSON.parse(run("dense-calibrated-shape-grade.mjs",33,x.s,x.w.join(",")));
  if(z.surviving)throw Error("unhandled dense placement");dense.push(z);
 }
 if(dense.length!==19||dense.reduce((n,z)=>n+z.checked,0)!==173154295583)throw Error("dense coverage changed");
 if(intermediate.some(z=>![6,7].includes(z.s)||!["16,19","17,18"].includes(z.w.join(",")))||intermediate.length!==4)throw Error("intermediate coverage changed");
 const matching=JSON.parse(run("thirty-three-joint-diameter-matching.mjs"));
 console.log(JSON.stringify({t:33,filtered:profiles.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),remainingLow,heavy:heavySummary,dense,intermediate,matching},null,2));
}finally{rmSync(dir,{recursive:true,force:true});}
