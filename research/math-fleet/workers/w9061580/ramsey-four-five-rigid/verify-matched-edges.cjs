'use strict';
const base=require('./verify-minimum-deficit.cjs');
const single=require('./verify-indexed-edge.cjs');
function matchingIndices(A,B,D,a){
 const out=[];
 for(const group of [0,20,21]){
  const ix=new Map;
  for(const [key,source] of D.ix){const accepted=source.filter(code=>{const t=D.tb[Math.floor(code/8192)];return group?t===group:t<=19});if(accepted.length)ix.set(key,accepted)}
  out.push(single.frameIndex(single.geometryIndex(A,B,{...D,ix},a)));
 }
 return out;
}
function runMatched(A,B,D,tables,a,b){
 const minVariance=[0,8,10];
 const rows=tables.map((index,i)=>single.fastOne(A,B,D,index,a,b,null,minVariance[i]));
 if(rows.some(r=>r.search.solutions!==0))throw Error('A balanced negative edge survived');
 return {root:[a,b],groups:rows.map(r=>r.search)};
}
if(require.main===module){
 const [A,B]=base.inputs(),D=base.catalogData(A,B),a=44,tables=matchingIndices(A,B,D,a),args=process.argv.slice(2).map(Number);
 const bs=args.length?args:B.map((_,i)=>i).filter(b=>D.tb[b]===19);
 for(const b of bs){if(D.tb[b]!==19)throw Error('This theorem requires the negative root of triangle count 19');console.log(JSON.stringify(runMatched(A,B,D,tables,a,b)))}
}
module.exports={matchingIndices,runMatched};
