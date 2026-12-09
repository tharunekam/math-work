'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {decide}=require('./branch-endpoints.cjs');
function prepare(n){
 const table=nineQuartetTable(gram),graphs=graphOrbits(n,8,n).map((edges,i)=>({edges,i})).filter(r=>coverAtMost(r.edges,5)&&!coverAtMost(r.edges,4));
 function one({edges,i},limit){const grade=makeGrade(n,edges,7,table,8,12);
  return {i,edges,...decide(n,edges,grade,limit,arbitraryPriority(n,edges))};}
 return {graphs,one};
}
module.exports={prepare};
if(require.main===module){const [n,part,parts,limit]=process.argv.slice(2).map(Number),{graphs,one}=prepare(n);
 for(let i=part;i<graphs.length;i+=parts)console.log(JSON.stringify(one(graphs[i],limit)));
}
