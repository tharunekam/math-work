"use strict";
const fs=require("node:fs");
const {makeTangent}=require("./tangent");
const {columnWeights}=require("./four-block-certificate");
const {suggest}=require("./suggest-profile");
const natural=require("../natural-normalized-21-169.json");
function candidate(n,d){
 const ref=natural.rows.find(row=>row.order===n),p=Array(n).fill(0);p[d]=1;
 const k=Math.round(21*n/61),h=Math.floor(n/2),groups=[k,h-k,n-h-k,k];
 const profile=suggest(p,n<=30?92:75),weights=columnWeights(profile),t=makeTangent(profile,groups,ref.permanent,weights);
 if(!t)return null;
 const lower=t.lower(p);if(lower<=0n)return null;
 return {n,first:d,groups,profile,weights,logLowerTrillionths:String(lower*1000000000000n/t.scale)};
}
function replay(records){
 for(const r of records){
  const p=Array(r.n).fill(0);p[r.first]=1;
  const ref=natural.rows.find(row=>row.order===r.n);
  const t=makeTangent(r.profile,r.groups,ref.permanent,r.weights);
  if(!t)throw Error("bad tangent");
  const margin=t.lower(p);if(margin<=0n||String(margin*1000000000000n/t.scale)!==r.logLowerTrillionths)throw Error("invalid margin");
 }
 return {verified:records.length,originalRootVerdict:null};
}
module.exports={candidate,replay};
if(require.main===module){
 const [mode,...args]=process.argv.slice(2);
 if(mode==="generate"){
   const n=Number(args[0]),rows=[];
   for(let d=2;d<n&&100*d*(d-1)<55*n*n;d++){const r=candidate(n,d);if(r)rows.push(r);}
   console.log(JSON.stringify(rows));
 }else if(mode==="replay"){const data=JSON.parse(fs.readFileSync(args[0]));const rows=Array.isArray(data)?data:Object.values(data.certificates).flat();console.log(JSON.stringify(replay(rows)));}
}
