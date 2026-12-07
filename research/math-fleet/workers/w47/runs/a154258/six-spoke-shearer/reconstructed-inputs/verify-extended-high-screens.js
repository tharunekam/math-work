"use strict";
const fs=require("node:fs"),path=require("node:path");
const {screenHighSupport,auditHighSupport,highCap}=require("./verify-high-support-screens.js");
function extendScreen(base,target,chunk=5000000){
 if(base.start!==1||target<=base.end)throw Error("invalid extension range");
 const slices=[],hits=[...base.lucas_hits];let tested=base.tested;
 for(let first=base.end+1;first<=target;first+=chunk){
  const last=Math.min(target,first+chunk-1);
  const s=screenHighSupport(base.S,base.mode,last,base.sieve_limit,first);
  auditHighSupport(s);slices.push({first,last,tested:s.tested,hits:s.lucas_hits});
  hits.push(...s.lucas_hits);tested+=s.tested;
 }
 const bound=highCap(base.S,base.mode,target,hits);
 return {S:base.S,mode:base.mode,base_end:base.end,base_cap:base.cap,end:target,chunk,slices,tested,lucas_hits:hits,...bound};
}
module.exports={extendScreen};
if(require.main===module){
 const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
 const prior=read("high-support-complete-308.json").files.flatMap(read);
 for(const name of process.argv.slice(2))for(const row of read(name)){
  const base=prior.find(z=>z.S.join(",")===row.S.join(",")&&z.mode===row.mode);
  if(!base||JSON.stringify(extendScreen(base,row.end,row.chunk))!==JSON.stringify(row))throw Error("unverified extension "+name);
  console.log(row.S.join(","),row.mode,row.base_cap,row.cap);
 }
}
