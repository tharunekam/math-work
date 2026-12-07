'use strict';
const {prepareCore,coreFilter}=require('./filter.cjs');
const {restoreWeights}=require('./weighted.cjs');
const {physicalResult}=require('./colour.cjs');
function scan(id,word,limit){
  const {system}=require('./restoration.cjs'),g=system(13,word);
  const t={profiles:0,admitted:0,intervals:0,nodes:0,colourNodes:0,limited:0,feasible:0,markedFlags:0,degreePass:0},undecided=[],witnesses=[];
  for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){
    t.markedFlags++;if(g.degree.some((d,k)=>d<(k===i||k===j?31:39)))continue;t.degreePass++;
    const z=prepareCore(word,[i,j]);
    const res=coreFilter(z,(e,L,H,need)=>{const r=restoreWeights(z,e,L,H,need,limit);t.nodes+=r.nodes;t.colourNodes+=r.colourNodes;if(r.limited){undecided.push([i,j,[...e]]);t.limited++;}if(r.answer){const graph=physicalResult(z,[i,j],r.answer);witnesses.push([i,j,[...e],graph.word]);t.feasible++;}});
    for(const k of ['profiles','admitted','intervals'])t[k]+=res[k];
  }
  return {id,t,undecided,witnesses};
}
module.exports={scan};
