'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
function run(){
 const graphs=graphOrbits(12,9,11),rows=[];
 for(let index=0;index<graphs.length;index++){
  const edges=graphs[index];if(coverAtMost(edges,4))continue;
  const neighbors=Array.from({length:12},()=>[]);
  for(const [a,b]of edges){neighbors[a].push(b);neighbors[b].push(a);}
  const has=(a,b)=>neighbors[a].includes(b);
  if(neighbors.some(row=>row.filter(v=>neighbors[v].length===1).length>1))continue;
  if(edges.some(([a,b])=>neighbors[a].some(v=>has(b,v))))continue;
  const induced=[];
  for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){
   const [a,b]=edges[i],[c,e]=edges[j];
   if(new Set([a,b,c,e]).size===4&&![a,b].some(u=>[c,e].some(v=>has(u,v))))induced.push([edges[i],edges[j]]);
  }
  if(!induced.length)continue;
  let commonMatePairs=0,ptolemyPairs=0;
  for(let a=0;a<12;a++)for(let b=a+1;b<12;b++){
   if(has(a,b))continue;
   const shared=neighbors[a].filter(v=>has(b,v));
   if(shared.length>1)throw Error('diameter four-cycle');
   if(!shared.length){
    const V=neighbors[a][0],W=neighbors[b][0];
    if(new Set([a,b,V,W]).size!==4||has(a,W)||has(b,V))throw Error('invalid Ptolemy pair');
    ptolemyPairs++;continue;
   }
   const V=shared[0];let found=false;
   for(const [A,B]of [[a,b],[b,a]])for(const W of neighbors[A]){
    if(new Set([A,B,V,W]).size===4&&!has(B,W)&&!has(V,W))found=true;
   }
   if(!found)throw Error('common mate lacks a valid third diameter');
   commonMatePairs++;
  }
  if(edges.length+commonMatePairs+ptolemyPairs!==66)throw Error('incomplete pair coverage');
  rows.push({index,diameters:edges.length,coverSix:!coverAtMost(edges,5),inducedMatching:induced[0],commonMatePairs,ptolemyPairs});
 }
 return {enumerated:graphs.length,eligible:rows.length,coverSix:rows.filter(r=>r.coverSix).length,rows};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
