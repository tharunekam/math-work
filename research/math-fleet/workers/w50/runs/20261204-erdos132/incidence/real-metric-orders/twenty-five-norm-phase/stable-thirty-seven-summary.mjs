// Component replay of the stable-F25 37-extra case. Run from this source directory.
import {spawnSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const tmp=mkdtempSync(join(tmpdir(),"erdos132-37-"));
function invoke(name,args=[],input){
 const p=spawnSync(process.execPath,[name,...args.map(String)],{input,encoding:"utf8",maxBuffer:256*1024*1024});
 if(p.error)throw p.error;
 if(p.status!==0)throw Error(name+" failed: "+p.stderr);
 return p;
}
const run=(name,...args)=>invoke(name,args).stdout;
const file=(name,content)=>{const f=join(tmp,name);writeFileSync(f,content);return f;};
const decode=line=>{const [_,t,s,w]=line.split(" ");return {s:Number(s),w:w.split(",").map(Number)};};
try{
 const raw=file("raw",run("inner-diameter-cover.mjs","--profiles",37,37,"--g8"));
 const P=run("filter-triangle-support-profiles.mjs",raw,"--g8").trim().split(/\r?\n/);
 if(P.length!==2052)throw Error("root profile count");
 const low=JSON.parse(run("low-support-cross-spectra.mjs",file("low",P.filter(l=>[3,5].includes(decode(l).s)).join("\n")),10000));
 const shapes=new Map();
 for(const r of low){if(r.samples.length!==r.unresolved)throw Error("incomplete low samples");
  for(const sample of r.samples){const w=sample.weights.slice().sort((a,b)=>a-b);shapes.set(w.join(","),w);}
 }
 const lowShapes=[...shapes.values()].filter(w=>residual(w,true).possible);
 if(lowShapes.length!==46||lowShapes.filter(w=>w.length===5).length!==1)throw Error("low physical profiles");
 const caps=run("outside-pin-bank-caps.mjs",file("profiles",P.join("\n"))).trim().split(/\r?\n/);
 const smallHeavy=caps.filter(l=>{const z=decode(l);return z.s>=6&&z.s<=8&&z.w.at(-1)>=20;});
 const product=JSON.parse(run("outside-pin-product.mjs",file("small-heavy",smallHeavy.join("\n"))));
 if(product.filter(z=>z.surviving).some(z=>z.s!==6||z.w.join(",")!=="5,10,25"))throw Error("new heavy survivor");
 const shell=JSON.parse(run("thirty-seven-heavy-weighted-shells.mjs",file("capacities",caps.join("\n"))));
 const dense=[];for(const z of P.map(decode).filter(z=>z.s>=6&&z.w.at(-1)===4)){
  const d=z.w.filter(x=>x===2).length,v=z.w.filter(x=>x===3).length,r=z.w.filter(x=>x===4).length;
  if(r===3){
   const stream=invoke("thirty-seven-three-rhombi-prefilter.mjs",[z.s,d,v,"--records"]);
   const coarse=JSON.parse(stream.stderr),final=JSON.parse(invoke("dense-calibrated-shape-grade.mjs",[37,z.s,z.w.join(","),"--selected"],stream.stdout).stdout);
   const expect={"17,0,14":13937,"18,0,14":201759,"19,0,14":49220,"18,2,13":10336}[[z.s,d,v].join()];
   if(coarse.passing!==final.selected||coarse.passing!==expect)throw Error("placement stream count");
   dense.push({s:z.s,w:z.w,checked:coarse.checked,prefilter:coarse.passing,surviving:final.surviving});
  }else dense.push(JSON.parse(run("dense-calibrated-shape-grade.mjs",37,z.s,z.w.join(","))));
 }
 if(dense.length!==44||dense.some(z=>z.surviving)||dense.reduce((u,z)=>u+z.checked,0)!==537411106117)throw Error("dense coverage");
 const parts={};
 for(const name of ["thirty-seven-eight-colour-two-large.mjs","thirty-seven-nine-colour-three-parent.mjs","thirty-seven-higher-three-parent.mjs","nonmedian-seven-hue-tag-cuts.mjs","audit-ordinary-five-weighted-cuts.mjs","audit-ordinary-five-component-contacts.mjs","audit-five-angle-contacts.mjs","nonmedian-weighted-tag-cuts.mjs","nonmedian-angle-tag-cuts.mjs"]){parts[name]=JSON.parse(run(name));}
 const line=JSON.parse(run("congruent-segment-occupied-support.mjs",7,10,"diameter","--examples-at",22));
 if(JSON.stringify(line.examples.map(v=>v.U))!=="[[0,1,2,3],[0,1,2,3,4]]")throw Error("diameter mark orbits");
 parts.line=line;
 console.log(JSON.stringify({filtered:P.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),lowShapes,product,shell,dense,parts},null,2));
}finally{rmSync(tmp,{recursive:true,force:true});}
