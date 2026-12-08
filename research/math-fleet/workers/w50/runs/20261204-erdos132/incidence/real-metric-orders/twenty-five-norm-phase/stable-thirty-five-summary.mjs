// Component replay for the 35-extra stable case. Run from this directory.
import {execFileSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const dir=mkdtempSync(join(tmpdir(),"erdos132-35-"));
const run=(name,...args)=>execFileSync(process.execPath,[name,...args.map(String)],{encoding:"utf8",maxBuffer:256*1024*1024});
const file=(name,data)=>{const path=join(dir,name);writeFileSync(path,data);return path;};
try{
 const raw=file("raw",run("inner-diameter-cover.mjs","--profiles",35,35,"--g8"));
 const P=run("filter-triangle-support-profiles.mjs",raw,"--g8").trim().split(/\r?\n/);
 const decode=line=>{const [_,t,s,w]=line.split(" ");return {s:Number(s),w:w.split(",").map(Number)};};
 const low=JSON.parse(run("low-support-cross-spectra.mjs",file("low",P.filter(l=>[3,5].includes(decode(l).s)).join("\n")),10000)),shapes=new Map();
 for(const row of low){if(row.samples.length!==row.unresolved)throw Error("incomplete low samples");for(const sample of row.samples){const w=[...sample.weights].sort((a,b)=>a-b);shapes.set(w.join(","),w);}}
 const remain=[...shapes.values()].filter(w=>residual(w,true).possible).map(w=>w.join(",")).sort();if(JSON.stringify(remain)!==JSON.stringify(["1,17,20","1,18,19","1,2,6,6,25","2,17,19","2,18,18","3,16,19","3,17,18","3,8,27","4,15,19","4,16,18","4,17,17","4,7,27","4,8,26","4,9,25","5,6,27","5,7,26","5,8,25","5,9,24","6,6,26","6,7,25","6,8,24","7,7,24"]))throw Error("unexpected low residual");
 const caps=run("outside-pin-bank-caps.mjs",file("all",P.join("\n"))).trim().split(/\r?\n/);
 const heavy=caps.filter(l=>{const z=decode(l);return z.s>=6&&z.w.at(-1)>=20;});
 const shell=heavy.filter(l=>decode(l).s>=12);
 if(shell.length!==53)throw Error("new heavy shell profiles");
 const coarse=JSON.parse(run("outside-pin-product.mjs",file("heavy",heavy.filter(l=>decode(l).s<12).join("\n"))));if(coarse.some(z=>z.surviving))throw Error("heavy residual");
 const shells=JSON.parse(run("heavy-root-two-pin-shell-caps.mjs",file("shell",shell.join("\n"))));
 const dense=P.map(decode).filter(z=>z.s>=6&&z.w.at(-1)===4).map(z=>JSON.parse(run("dense-calibrated-shape-grade.mjs",35,z.s,z.w.join(","))));
 if(dense.length!==40||dense.some(z=>z.surviving)||dense.reduce((u,z)=>u+z.checked,0)!==525488535591)throw Error("dense coverage");
 const inputs=[[3,8,27,9,25,70,108],[3,8,27,10,25,31,69],[4,7,27,9,26,66,104],[4,7,27,10,26,27,65],[4,8,26,9,23,47,85],[4,8,26,10,23,8,46],[4,9,25,9,21,30,68],[5,6,27,9,27,64,102],[5,6,27,10,27,25,63],[5,7,26,9,25,44,82],[5,7,26,10,25,5,43],[5,8,25,9,22,26,64],[5,9,24,9,20,10,48],[6,6,26,9,25,43,81],[6,6,26,10,25,4,42],[6,7,25,9,23,24,62],[6,8,24,9,20,7,45],[7,7,24,9,21,6,44]],nested=[];
 for(const [a,b,m,K,Q,D,U] of inputs){const quota=JSON.parse(run("nine-hue-inner-quotas.mjs",m,Q,D,U,K));const small=run("nested-cross-palette-quotas.mjs",file("quota",JSON.stringify(quota)),7).trim().split(/\r?\n/).filter(Boolean).map(JSON.parse).filter(x=>x.witness);
  for(const x of small)if(!["4,5,5,5,5","5,5,5,5,5"].includes(x.row.w.join(",")))throw Error("new terminal shape");nested.push({a,b,m,K,scalar:quota.scalar,terminal:small.map(z=>z.row.w)});}
 const joint=JSON.parse(run("thirty-five-two-large-root-join.mjs"));
 const sixRhombus=JSON.parse(run("ordinary-six-rhombus-frequency.mjs"));
 console.log(JSON.stringify({filtered:P.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),remain,dense,heavy:coarse,heavyShellProfiles:shell.length,shells,nested,joint,sixRhombus},null,2));
}finally{rmSync(dir,{recursive:true,force:true});}
