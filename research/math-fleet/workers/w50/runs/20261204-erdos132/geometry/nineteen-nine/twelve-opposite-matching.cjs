'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {decide}=require('./branch-endpoints.cjs');
const {nineQuartetTable}=require('./small-secondary-endpoints.cjs');
const {makeGrade}=require('./seventeen-eight-shell.cjs');
const {gram}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');

function matchingPriority(edges){
 const n=12,degrees=Array(n).fill(0);for(const [a,b]of edges){degrees[a]++;degrees[b]++;}
 const weight=a=>degrees[a]+degrees[(a+6)%n];
 const pivot=Array.from({length:n},(_,i)=>i).sort((a,b)=>weight(b)-weight(a))[0];
 const order=[0,6,3,9,1,7,4,10,2,8,5,11].map(a=>(a+pivot)%n);
 const entries=[];let e=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   const x=order.indexOf(a),y=order.indexOf(b),l=Math.min(x,y),h=Math.max(x,y);
   entries.push({e:e++,score:Math.floor(h/2)*n*n+Math.floor(l/2)*4+2*(x%2)+(y%2)});
 }
 return entries.sort((a,b)=>a.score-b.score).map(v=>v.e);
}
function run(part=0,parts=1,limit=30000){
 const graphs=graphOrbits(12,8,12).map((edges,i)=>({edges,i})).filter(r=>!coverAtMost(r.edges,5));
 const table=nineQuartetTable(gram),results=[];
 for(let k=part;k<graphs.length;k+=parts){
   const {i,edges}=graphs[k],grade=makeGrade(12,edges,7,table,8,12);
   results.push({i,edges,...decide(12,edges,grade,limit,matchingPriority(edges))});
 }
 return results;
}
module.exports={matchingPriority,run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
