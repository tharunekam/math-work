"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {runtime}=require("./cell-core51");
const {anchor52}=require("./fixed-law52");
const {exactDomain}=require("./exact-domain");
const {domain,compare}=require("./affine-quota");
const n=51,sources={};
for(const k of ["tangent","four-block-certificate","transposition-panels"])sources[k+".js"]=fs.readFileSync(path.join(__dirname,"arithmetic/column-block-capacity/"+k+".js"),"utf8");
const P=require("./arithmetic/natural-normalized-21-169.json").rows.find(x=>x.order===n),q=runtime({sources,data:{}}),log=q.get("tangent").logBounds,G=q.get("transposition-panels").groups(n);
function derive(L,pr){
 const fixed=pr.map((v,i)=>[i+1,v]),d=exactDomain(n,L,fixed,domain);assert(d);
 const anchor=anchor52({sources,natural:{naturalPermanent:P.permanent}},runtime,d.center,G);
 const row=compare(anchor,d,log);return {pr,lower:row.lower,strict:row.strict,forms:d.forms};
}
module.exports={derive};
if(require.main===module){const L=+process.argv[2];for(const file of process.argv.slice(3)){const rows=JSON.parse(fs.readFileSync(file));for(const r of rows)assert.deepEqual(derive(L,r.pr),r);console.log(file,rows.length);}}
