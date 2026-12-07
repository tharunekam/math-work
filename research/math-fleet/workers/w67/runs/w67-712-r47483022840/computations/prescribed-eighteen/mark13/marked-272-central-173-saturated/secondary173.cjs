'use strict';
const {system}=require('./restoration.cjs'),f=require('./filter.cjs'),{colourModel}=require('./alternate.cjs'),{physicalResult}=require('./colour.cjs');
function secondary(id,word,limit){
 const g=system(13,word),res={id,profiles:0,nodes:0,undecided:[],feasible:[]};
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){if(g.degree.some((v,k)=>v<(k===i||k===j?31:39)))continue;const z=f.prepareCore(word,[i,j]);
  f.coreFilter(z,(e,L,H,need)=>{res.profiles++;const r=colourModel(z,e,L,H,need,limit);res.nodes+=r.nodes;if(r.cut)res.undecided.push([i,j,[...e]]);if(r.answer)res.feasible.push([i,j,[...e],physicalResult(z,[i,j],r.answer).word]);});
 }
 return res;
}
module.exports={secondary};
