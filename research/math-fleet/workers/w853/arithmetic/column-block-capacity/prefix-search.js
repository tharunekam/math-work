"use strict";
const {makeTangent}=require("./tangent");
const {columnWeights}=require("./four-block-certificate");
const {suggest}=require("./suggest-profile");
const natural=require("../natural-normalized-21-169.json");
const {naturalCut}=require("./natural-cut");
const occupancies=require("../natural-occupancy-21-36.json");
function search(n,first,maxNodes=10000,maxDepth=n-1){
 const occ=occupancies.find(v=>v.n===n);
 const k=Math.round(21*n/61),h=Math.floor(n/2),groups=[k,h-k,n-h-k,k],per=natural.rows.find(r=>r.order===n).permanent;
 const placed=Array(n).fill(0),prefix=[first];placed[first]=1;
 const profiles=[],cuts=[],open=[];let visited=0,newPlanes=0;
 function visit(planes){
   visited++;
   if(visited>maxNodes){open.push(prefix.slice());return;}
   if(occ){const result=naturalCut(placed,occ);if(result){cuts.push({prefix:prefix.slice(),natural:result});return;}}
   for(let j=planes.length-1;j>=0;j--){const [index,t]=planes[j],score=t.lower(placed);if(score>0n){cuts.push({prefix:prefix.slice(),index});return;}}
   const profile=suggest(placed,n<=30?92:75),weights=columnWeights(profile),t=makeTangent(profile,groups,per,weights);
   let next=planes;
   if(t){
     const index=profiles.length;profiles.push({profile,weights});newPlanes++;
     if(t.lower(placed)>0n){cuts.push({prefix:prefix.slice(),index});return;}
     next=planes.concat([[index,t]]);
   }
   if(prefix.length>=maxDepth||prefix.length===n-1){open.push(prefix.slice());return;}
   const v=prefix.length+1;
   for(let d=1;d<n;d++)if(!placed[d]){placed[d]=v;prefix.push(d);visit(next);prefix.pop();placed[d]=0;}
 }
 visit([]);
 const used=[...new Set(cuts.filter(x=>x.index!==undefined).map(x=>x.index))],remap=new Map(used.map((v,i)=>[v,i]));
 return {n,first,groups,visited,newPlanes,profiles:used.map(j=>profiles[j]),cuts:cuts.map(c=>c.natural?c:{...c,index:remap.get(c.index)}),open};
}
module.exports={search};
