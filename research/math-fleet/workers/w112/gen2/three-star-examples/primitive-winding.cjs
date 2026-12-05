"use strict";
const {face,facets,key,same,sub,det,modRank}=require("./verify.cjs");
const core=[0,1];
const colors=[2,3,4];
const rows=colors.map(c=>face(core,c)), tops=[];
let label=5;
for(const turns of [2,3]){
  const count=3*turns;
  for(let i=0;i<count;i++){
    tops.push(face(core,colors[i%3],colors[(i+1)%3],label+i));
    tops.push(face(core,colors[i%3],label+(i+count-1)%count,label+i));
  }
  label+=count;
}
const middle=[...new Map(tops.flatMap(facets).filter(h=>rows.some(r=>sub(r,h))).map(h=>[key(h),h])).values()];
const d=middle.map(h=>tops.map(t=>{const i=facets(t).findIndex(f=>same(f,h));return i<0?0:(-1)**i;}));
const privateRows=middle.map((h,i)=>({h,i})).filter(k=>k.h.at(-1)>=5);
const drop=new Set([privateRows.find(k=>k.h.at(-1)<11).i,privateRows.find(k=>k.h.at(-1)>=11).i]);
const shared=middle.findIndex(h=>same(h,face(core,2,3)));
const selectedRows=[...privateRows.map(k=>k.i).filter(i=>!drop.has(i)),shared];
if(selectedRows.length!==29||tops.length!==30)throw Error("unexpected dimension");
const omittedChecks=tops.map((top,j)=>{
  const cut=d.map(r=>r.filter((_,i)=>i!==j)), winding=j<12?3:2;
  const mod=modRank(cut,winding),minor=det(selectedRows.map(i=>cut[i]));
  if(mod>=29||minor!==BigInt(winding)&&minor!== -BigInt(winding))throw Error("incorrect witness");
  return {omitted:j,obstructingPrime:winding,rankModPrime:mod,explicitPhysicalMinor:Number(minor)};
});
const summary={rows,topCount:tops.length,middleCount:middle.length,rank:29,numericRankMod2:modRank(d,2),
  numericRankMod3:modRank(d,3),explicitMinorRows:selectedRows.map(i=>middle[i]),omittedChecks};
process.stdout.write(JSON.stringify(summary,null,2)+"\n");
