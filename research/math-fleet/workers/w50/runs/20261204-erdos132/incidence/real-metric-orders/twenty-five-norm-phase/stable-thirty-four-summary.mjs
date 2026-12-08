// Component replay for the 34-extra stable case. Run from this directory.
import {execFileSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const dir=mkdtempSync(join(tmpdir(),"erdos132-34-"));
const run=(name,...args)=>execFileSync(process.execPath,[name,...args.map(String)],{encoding:"utf8",maxBuffer:256*1024*1024});
const file=(name,data)=>{const path=join(dir,name);writeFileSync(path,data);return path;};
try{
 const raw=file("raw",run("inner-diameter-cover.mjs","--profiles",34,34,"--g8"));
 const P=run("filter-triangle-support-profiles.mjs",raw,"--g8").trim().split(/\r?\n/);
 const decode=line=>{const [_,t,s,w]=line.split(" ");return {s:Number(s),w:w.split(",").map(Number)};};
 const low=JSON.parse(run("low-support-cross-spectra.mjs",file("low",P.filter(l=>[3,5].includes(decode(l).s)).join("\n")),10000)),shapes=new Map();
 for(const row of low){if(row.samples.length!==row.unresolved)throw Error("incomplete low samples");for(const sample of row.samples){const w=[...sample.weights].sort((a,b)=>a-b);shapes.set(w.join(","),w);}}
 const remain=[...shapes.values()].filter(w=>residual(w,true).possible).map(w=>w.join(",")).sort();if(JSON.stringify(remain)!==JSON.stringify(["1,16,20","1,17,19","1,18,18","1,2,5,6,25","1,3,4,6,25","2,16,19","2,17,18","2,2,5,5,25","2,7,28","3,15,19","3,16,18","3,17,17","3,6,28","3,8,26","4,14,19","4,5,28","4,7,26","4,8,25","4,9,24","5,6,26","5,7,25","5,8,24","6,6,25","6,7,24"]))throw Error("unexpected low residual");
 const caps=run("outside-pin-bank-caps.mjs",file("all",P.join("\n"))).trim().split(/\r?\n/);
 const heavy=caps.filter(l=>{const z=decode(l);return z.s>=6&&z.w.at(-1)>=20;});
 const shell=heavy.map(decode).filter(z=>z.s===13);if(shell.length!==16||shell.some(z=>![27,28].includes(z.w.at(-1))))throw Error("new heavy shell sizes");
 const coarse=JSON.parse(run("outside-pin-product.mjs",file("heavy",heavy.filter(l=>decode(l).s!==13).join("\n"))));if(coarse.some(z=>z.surviving))throw Error("heavy residual");
 const shells=JSON.parse(run("thirteen-digit-heavy-norm-shells.mjs"));
 const dense=P.map(decode).filter(z=>z.s>=6&&z.w.at(-1)===4).map(z=>JSON.parse(run("dense-calibrated-shape-grade.mjs",34,z.s,z.w.join(","))));
 if(dense.length!==28||dense.some(z=>z.surviving)||dense.reduce((u,z)=>u+z.checked,0)!==449962496819)throw Error("dense coverage");
 const inputs=[[3,8,26,9,24,52,89],[3,8,26,10,24,14,51],[4,7,26,9,25,48,85],[4,7,26,10,25,10,47],[4,8,25,9,22,30,67],[4,9,24,9,20,14,51],[5,6,26,9,26,46,83],[5,6,26,10,26,8,45],[5,7,25,9,24,27,64],[5,8,24,9,21,10,47],[6,6,25,9,24,26,63],[6,7,24,9,22,8,45]],nested=[];
 for(const [a,b,m,K,Q,D,U] of inputs){const quota=JSON.parse(run("nine-hue-inner-quotas.mjs",m,Q,D,U,K));const small=run("nested-cross-palette-quotas.mjs",file("quota",JSON.stringify(quota)),7).trim().split(/\r?\n/).filter(Boolean).map(JSON.parse).filter(x=>x.witness);
  for(const x of small)if(!["4,5,5,5,5","5,5,5,5,5"].includes(x.row.w.join(",")))throw Error("new terminal shape");nested.push({a,b,m,K,scalar:quota.scalar,terminal:small.map(z=>z.row.w)});}
 const joint=JSON.parse(run("thirty-four-joint-diameter-partitions.mjs")),ring=JSON.parse(run("twenty-distinct-diameter-six.mjs"));
 console.log(JSON.stringify({filtered:P.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),remain,dense,heavy:coarse,heavyShellProfiles:shell.length,shells,nested,joint,ring},null,2));
}finally{rmSync(dir,{recursive:true,force:true});}
