"use strict";
const fs=require("node:fs");
const n=+process.argv[2],start=+process.argv[3],stop=+process.argv[4];
const raw=JSON.parse(fs.readFileSync("high-capacity-58.json")).shelves,base=fs.readFileSync("cutoff-58-block.js","utf8");
const out=[],bins=[45,48,50,52,53,54,55];
for(let L=start;L<=stop;L+=2){
 const cap=bins.find(z=>L*1000<=z*n*n);
 const avail=raw.filter(v=>v.lo*n*n<=L*1000&&L*1000<=v.cap*n*n);if(!cap||!avail.length)throw Error("missing static tier");
 const gain=Math.floor(Math.max(...avail.map(v=>v.weightedCoefficientFloor))*1000-.00001);
 const table=/\[\[55,54,1406\].*?\[126,100,1408\]\]/,src=base.replace(table,JSON.stringify([[cap,L,gain]])).replace("ql=q(lo,1000)","ql=q(lo,"+n+"*"+n+")").replace("for(const v of geom.rows){","for(const v of geom.rows.filter(v=>v.order==="+n+")){").replace('q("1.19310"),worst','q(1),worst');
 const local="reflection-lattice-"+n+"-"+L+".js";if(src.includes("[55,54,1406]")||!src.includes("v.order==="+n)||!src.includes("ql=q(lo,"+n+"*"+n+")"))throw Error("source shape");
 fs.writeFileSync(local,src);const z=require("./"+local).verify(require("./natural-profile/profile.json"),require("./interpolation-shape"));
 const b=z.shelves[0];out.push({n,L,cap,gain,reference:avail.map(v=>[v.lo,v.cap,v.weightedCoefficientFloor]),adjustedLower:b.adjustedLower});}
console.log(JSON.stringify(out));
