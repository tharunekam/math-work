// Component replay of the stable-F25 36-extra case. Run from this source directory.
import {spawnSync} from "node:child_process";
import {mkdtempSync,writeFileSync,rmSync} from "node:fs";
import {tmpdir} from "node:os";
import {join} from "node:path";
import {residual} from "./classified-inner-spectra.mjs";
const tmp=mkdtempSync(join(tmpdir(),"erdos132-36-"));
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
 const raw=file("raw",run("inner-diameter-cover.mjs","--profiles",36,36,"--g8"));
 const P=run("filter-triangle-support-profiles.mjs",raw,"--g8").trim().split(/\r?\n/);
 if(P.length!==1636)throw Error("root profile count");
 const low=JSON.parse(run("low-support-cross-spectra.mjs",file("low",P.filter(l=>[3,5].includes(decode(l).s)).join("\n")),10000));
 const shapes=new Map();
 for(const r of low){if(r.samples.length!==r.unresolved)throw Error("incomplete low samples");
  for(const sample of r.samples){const w=sample.weights.slice().sort((a,b)=>a-b);shapes.set(w.join(","),w);}
 }
 const lowShapes=[...shapes.values()].filter(w=>residual(w,true).possible);
 if(lowShapes.length!==33||lowShapes.filter(w=>w.length===5).length!==1)throw Error("low physical profiles");
 const caps=run("outside-pin-bank-caps.mjs",file("profiles",P.join("\n"))).trim().split(/\r?\n/);
 const smallHeavy=caps.filter(l=>{const z=decode(l);return z.s>=6&&z.s<=8&&z.w.at(-1)>=20;});
 const product=JSON.parse(run("outside-pin-product.mjs",file("small-heavy",smallHeavy.join("\n"))));
 if(product.filter(z=>z.surviving).some(z=>z.s!==6||z.w.join(",")!=="5,9,25"))throw Error("new heavy survivor");
 const shell=JSON.parse(run("thirty-six-heavy-weighted-shells.mjs",file("capacities",caps.join("\n"))));
 const dense=[];for(const z of P.map(decode).filter(z=>z.s>=6&&z.w.at(-1)===4)){
  const d=z.w.filter(x=>x===2).length,v=z.w.filter(x=>x===3).length,r=z.w.filter(x=>x===4).length;
  if(d===1&&v===13&&r===3){
   const stream=invoke("t36-three-rhombi-weighted-prefilter.mjs",[z.s,"--records"]);
   const coarse=JSON.parse(stream.stderr),final=JSON.parse(invoke("dense-calibrated-shape-grade.mjs",[36,z.s,z.w.join(","),"--selected"],stream.stdout).stdout);
   if(coarse.passing!==final.selected||coarse.passing!==(z.s===17?39728:4))throw Error("placement stream count");
   dense.push({s:z.s,w:z.w,checked:coarse.checked,prefilter:coarse.passing,surviving:final.surviving});
  }else dense.push(JSON.parse(run("dense-calibrated-shape-grade.mjs",36,z.s,z.w.join(","))));
 }
 if(dense.length!==40||dense.some(z=>z.surviving)||dense.reduce((u,z)=>u+z.checked,0)!==546577940529)throw Error("dense coverage");
 const parts={};
 for(const name of ["thirty-six-eight-colour-two-large.mjs","thirty-six-nine-colour-three-parent.mjs","thirty-six-nested-three-parent-quotas.mjs","twenty-eight-one-deep-eleven-spectra.mjs","audit-ordinary-five-weighted-cuts.mjs","audit-ordinary-five-component-contacts.mjs","audit-five-angle-contacts.mjs","nonmedian-weighted-tag-cuts.mjs","nonmedian-angle-tag-cuts.mjs"]){parts[name]=JSON.parse(run(name));}
 console.log(JSON.stringify({filtered:P.length,low:low.map(({s,profiles,checked,unresolved})=>({s,profiles,checked,unresolved})),lowShapes,product,shell,dense,parts},null,2));
}finally{rmSync(tmp,{recursive:true,force:true});}
