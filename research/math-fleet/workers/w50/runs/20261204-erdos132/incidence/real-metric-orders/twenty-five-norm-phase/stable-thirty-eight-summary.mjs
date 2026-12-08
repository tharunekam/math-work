// Complete stable-F25 conventional replay for 38 extra sites from this directory.
import {spawnSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const temp=mkdtempSync(join(tmpdir(),"erdos132-38-"));
function invoke(name,args=[],input){
 const p=spawnSync(process.execPath,[name,...args.map(String)],{input,encoding:"utf8",maxBuffer:256*1024*1024});
 if(p.error)throw p.error;if(p.status!==0)throw Error(name+" "+p.stderr);return p;
}
const run=(name,...args)=>invoke(name,args).stdout;
const file=(name,source)=>{const p=join(temp,name);writeFileSync(p,source);return p;};
const decode=line=>{const [label,t,s,w]=line.split(" ");return {s:+s,w:w.split(",").map(Number)};};
try{
 const raw=run("inner-diameter-cover.mjs","--profiles",38,38,"--g8");
 const P=run("filter-triangle-support-profiles.mjs",file("raw",raw),"--g8").trim().split(/\r?\n/);
 if(P.length!==2557)throw Error("root count");
 const low=JSON.parse(run("low-support-cross-spectra.mjs",file("low",P.filter(l=>[3,5].includes(decode(l).s)).join("\n")),10000));
 const shapes=new Map();for(const r of low){if(r.samples.length!==r.unresolved)throw Error("truncated low scan");for(const item of r.samples){const w=item.weights.slice().sort((a,b)=>a-b);shapes.set(w.join(),w);}}
 const physical=[...shapes.values()].filter(w=>residual(w,true).possible);
 const lowCuts=JSON.parse(run("thirty-eight-low-cut-grades.mjs"));
 if(lowCuts.unresolved.length||lowCuts.rows.length!==93||physical.length!==61||physical.filter(x=>x.length===3).length!==52)throw Error("low cuts");
 const lowKeys=new Set(lowCuts.rows.map(o=>o.weights.join()));
 // Some low cases have no compatible budget K>=8, hence need no nested cut.
 for(const w of physical){const E=w.reduce((z,x)=>z+x*(x-1)/2,0),K=1+Math.floor((E-1)/(39+w.length));if(K>=Math.max(8,w.at(-1)>19?9:8)&&!lowKeys.has(w.join()))throw Error("missing low weight");}
 const mid=JSON.parse(run("thirty-eight-low-cut-grades.mjs","--intermediate"));
 const found=raw.split(/\r?\n/).filter(l=>l.startsWith("profile ")).map(decode).filter(({s,w})=>s>=6&&w.at(-1)>4&&w.at(-1)<20&&w.reduce((q,x)=>q+x*(x-1)/2,0)>=7*(39+s)+1);
 if(mid.unresolved.length||mid.rows.length!==16||found.length!==16||found.some(({s,w})=>!mid.rows.some(z=>z.n===s+38&&z.weights.join()===w.join()&&z.K===8)))throw Error("intermediate coverage");
 const caps=run("outside-pin-bank-caps.mjs",file("filtered",P.join("\n"))).trim().split(/\r?\n/);
 const heavy=caps.filter(l=>{const {s,w}=decode(l);return s>=6&&s<=8&&w.at(-1)>=20;});
 const product=JSON.parse(run("outside-pin-product.mjs",file("heavy",heavy.join("\n"))));
 for(const z of product.filter(x=>x.surviving))if(z.s!==6||!lowCuts.rows.some(x=>x.weights.join()===z.w.join()&&x.n===44))throw Error("uncovered heavy root");
 const shells=JSON.parse(run("thirty-seven-heavy-weighted-shells.mjs",file("caps",caps.join("\n")),38));
 const dense=[];for(const {s,w} of P.map(decode).filter(o=>o.s>=6&&o.w.at(-1)===4)){
  const r=w.filter(x=>x===4).length,d=w.filter(x=>x===2).length,t=w.filter(x=>x===3).length;
  if(r!==3){dense.push(JSON.parse(run("dense-calibrated-shape-grade.mjs",38,s,w.join(","))));continue;}
  const rough=invoke("thirty-seven-three-rhombi-prefilter.mjs",[s,d,t,"--records"]),base=JSON.parse(rough.stderr);
  if(s===18){const chart=invoke("dense-calibrated-shape-grade.mjs",[38,s,w.join(","),"--selected","--charts"],rough.stdout);
   const before=JSON.parse(chart.stderr),after=JSON.parse(invoke("thirty-eight-three-rhombi-final.mjs",[],chart.stdout).stdout);
   if(before.selected!==base.passing||before.surviving!==42||after.charts!==before.chartCount)throw Error("last chart coverage");
   dense.push({s,w,checked:base.checked,passing:base.passing,before,after,surviving:after.surviving});
  }else{const f=JSON.parse(invoke("dense-calibrated-shape-grade.mjs",[38,s,w.join(","),"--selected"],rough.stdout).stdout);
   if(f.selected!==base.passing||s!==19)throw Error("three rhombus support");dense.push({s,w,checked:base.checked,passing:base.passing,surviving:f.surviving});}
 }
 if(dense.length!==40||dense.reduce((q,x)=>q+x.checked,0)!==502719625088||dense.some(x=>x.surviving))throw Error("dense coverage");
 const dependencies={};for(const name of ["three-aligned-rhombi-one-bank.mjs","three-rhombi-seven-colour-frequencies.mjs","three-rhombi-seventh-unknown.mjs","single-norm-diameter-markers.mjs","unrestricted-nine-hue-ring.mjs","one-new-length-heron.mjs","linked-two-new-lengths.mjs","algebraic-metric-pins.mjs","six-site-palette-elimination.mjs"]){dependencies[name]=JSON.parse(run(name));}
 console.log(JSON.stringify({filtered:P.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),physical,lowCuts,mid,product,shells,dense,dependencies},null,2));
}finally{rmSync(temp,{recursive:true,force:true});}
