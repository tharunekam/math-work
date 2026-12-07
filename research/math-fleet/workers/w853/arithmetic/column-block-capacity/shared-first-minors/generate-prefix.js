"use strict";
const {readFileSync}=require("node:fs");
const {join}=require("node:path");
const {execFileSync}=require("node:child_process");
const load=require("../order28/complete-replay/loader");
function generate(files,fastSource,prefix,maxNodes=6500){
 const order=31,normal=load(files);
 const candidate=load({...files,"four-block-certificate.js":fastSource});
 const p=candidate.search(order,prefix[0],maxNodes,order-1,prefix,candidate.energy);
 const r=normal.check(p),alternative=candidate.check(p);
 if(JSON.stringify(r)!==JSON.stringify(alternative))throw Error("verifiers disagree");
 return {p,r};
}
module.exports={generate};
if(require.main===module){
 const root=process.argv[2],prefix=JSON.parse(process.argv[3]),max=Number(process.argv[4]||6500);
 if(!root||!Array.isArray(prefix)||!prefix.length||!Number.isSafeInteger(max)||max<1)throw Error("node generate-prefix.js CHECKOUT '[8,4]' 6500");
 const deps=require("../order28/complete-replay/digests.json"),files={};
 for(const [name,sha] of Object.entries(deps))files[name]=execFileSync("git",["-C",root,"cat-file","blob",sha],{encoding:"utf8",maxBuffer:16*1024*1024});
 const fast=readFileSync(join(__dirname,"four-block-common-denominator.js"),"utf8");
 console.log(JSON.stringify(generate(files,fast,prefix,max)));
}
