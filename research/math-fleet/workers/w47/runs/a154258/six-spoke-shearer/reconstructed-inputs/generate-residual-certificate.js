"use strict";
const fs=require("node:fs"),path=require("node:path");
const {fastPeriodExtension}=require("./fast-gaussian-root-search.js");
const {makeDiagonal,auditDiagonal}=require("./verify-diagonal-witnesses.js");
const {jointResidueCensus}=require("./joint-cyclotomic-census.js");
const {independentJointCensus}=require("./audit-joint-crt.js");
const {candidateCollisionGraph,scheduleGaps,evaluateGapRange}=require("./verify-two-color-gaps.js");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function fieldCertificate(n,d,qs){
 const ext=fastPeriodExtension(n,d,qs);ext.elements.sort((a,b)=>a.q-b.q);const joint=makeDiagonal(n,ext);auditDiagonal(n,ext,joint);return {ext,joint};
}
function crtCertificate(n,order,rows){
 const ds=rows.map(z=>z.joint);const census=jointResidueCensus(n,order,ds);
 const audit=independentJointCensus(n,order,ds,census);return {degrees:ds.map(z=>z.degree),census,audit};
}
function gapCertificate(C,gaps,first,last){
 const a=evaluateGapRange(C,gaps,first,last,false),b=evaluateGapRange(C,gaps,first,last,true);
 if(JSON.stringify(a)!==JSON.stringify(b))throw Error("independent gap residues disagree");return a;
}
module.exports={fieldCertificate,crtCertificate,gapCertificate};
if(require.main===module){
 const [kind,output,...args]=process.argv.slice(2),base=read("1119-partial-orders.json");
 if(!output)throw Error("Usage: node generate-residual-certificate.js field|crt|gap OUTPUT PARAMETERS");
 let obj;
 if(kind==="field"){const d=Number(args[0]),qs=read("1119-higher-period-markers.json")[d];
  if(!qs||qs.length<1)throw Error("unregistered degree");obj=fieldCertificate(BigInt(base.cofactor),d,qs);
 }else if(kind==="crt"){const ds=args.map(Number);const rows=ds.map(d=>read("1119-synchronized-degree-"+d+".json"));
  for(const z of rows)auditDiagonal(BigInt(base.cofactor),z.ext,z.joint);obj=crtCertificate(BigInt(base.cofactor),base.orders,rows);
 }else if(kind==="gap"){const first=Number(args[0]),last=Number(args[1]),C=BigInt(read("composite-2139-source.json").residual);
  const gs=[0,1].map(p=>candidateCollisionGraph(C,[23,31],p)),{result}=scheduleGaps(C,gs);
  obj=gapCertificate(C,result,first,last);
 }else throw Error("unknown certificate kind");
 fs.writeFileSync(output,JSON.stringify(obj)+"\n",{flag:"wx"});
}
