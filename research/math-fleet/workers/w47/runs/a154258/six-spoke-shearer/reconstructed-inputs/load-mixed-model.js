"use strict";
const fs=require("node:fs"),path=require("node:path");
const {refinedCap}=require("./verify-refined-primitive-caps.js");
function mixedModel(read){
 const model=read("complete-model-inputs.json"),manifest=read("mixed-model-sources.json");
 function cut(s,mode,cap){const v=model.data.R[s.join(",")],i=mode===3?1:0;v[i]=Math.min(v[i],cap);}
 for(const row of read("refined-primitive-caps.json").files.flatMap(read))cut(row.S,row.mode,row.cap);
 for(const rec of manifest.extensions){const z=read(rec.file)[0],v=refinedCap(z);if(v.cap!==rec.cap)throw Error("cutoff");cut(z.S,z.mode,v.cap);}
 const prod=read(manifest.progression_file);cut(prod.S,prod.mode,prod.cap);
 const cert=read("1119-cyclotomic-count-20.json");if(cert.explicit.primitive_cap!==cert.independent.primitive_cap)throw Error("CRT methods");
 cut([13,17,29],1,cert.explicit.primitive_cap);
 for(const v of read("exact-pair-frontiers.json").files.flatMap(read)){
   const target=model.data.known[v.support.join(",")].find(x=>x.prime===v.prime);
   if(!target||target.exact)throw Error("pair residue registration");target.exact=v.exact;
 }
 return model;
}
module.exports={mixedModel};
if(require.main===module){const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));if(JSON.stringify(mixedModel(read))!==JSON.stringify(read("mixed-model-inputs.json")))throw Error("materialized model differs");console.log("Verified weighted-pair model inputs.");}
