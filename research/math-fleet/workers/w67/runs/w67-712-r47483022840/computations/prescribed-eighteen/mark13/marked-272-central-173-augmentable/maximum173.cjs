'use strict';
const {system}=require('./restoration.cjs'),{lattice,registry}=require('./physical.cjs');
function saturatedSelection(words){
 const k=lattice(13),list=[],augmentationDegrees={};
 for(const[i,w]of words.entries()){const v=Uint8Array.from(w,Number);let addable=0;
  for(let j=0;j<v.length;j++)if(!v[j]&&!k.other[j].some(row=>row.every(t=>v[t])))addable++;
  augmentationDegrees[addable]=(augmentationDegrees[addable]||0)+1;if(addable===0)list.push(i);
 }
 return {ids:list,augmentationDegrees};
}
function deletionCoverage(words){
 const {twinGroups}=require('./restoration.cjs'),k=lattice(13);k.unmarked=true;
 const reg=registry(k),all=Array.from({length:13},(_,i)=>i);let physical=0,orbits=0;
 for(const w of words){const g=system(13,w),t=twinGroups(g,all),cl=[];t.forEach((c,k)=>c.forEach(i=>cl[i]=k));const marks=new Set;
  for(let j=0;j<k.points.length;j++)if(w[j]==='1'){physical++;const ident=k.points[j].map(i=>cl[i]).sort((a,b)=>a-b).join(',');if(marks.has(ident))continue;marks.add(ident);orbits++;
   const v=Uint8Array.from(w,Number);v[j]=0;reg.insert(v);}
 }
 return {physical,orbits,types:reg.words.length,words:reg.words.map(x=>x.join(''))};
}
module.exports={saturatedSelection,deletionCoverage};
