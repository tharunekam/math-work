'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {rangeProp,decide}=require('./branch-endpoints.cjs');
const {inducedPalette}=require('./thirteen-secondary-endpoints.cjs');
const {nineQuartetTable,nineQuartets,orderedBisectors}=require('./small-secondary-endpoints.cjs');
const {pathOrder}=require('../sparse-shell/diameter-path-order.js');
const {matchingDirectionOrder}=require('../sparse-shell/matching-direction-order.js');
const {gram,congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');

function makeGrade(n,edges,cap=7,table=null,minSeven=8,minEight=12){
 const id=Array.from({length:n},()=>[]);let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=j++;
 const frame=congruentFrames(arg=>rangeProp(arg,cap,8),cap,9),idx=edges.map(([a,b])=>id[a][b]);
 const steps=table?[pathOrder(n,idx),matchingDirectionOrder(n,idx),orderedBisectors(n),nineQuartets(n,table,50)]:[];
 return arg=>{let seed=arg.seed;for(;;){
   const q=frame({...arg,seed});if(!q.ok)return q;const d=q.domains;let changed=false;
   for(const s of steps){const r=s(d);if(!r.ok)return r;changed||=r.changed;}
   if(changed){seed=d;continue;}
   if(n>=minEight){const r=inducedPalette(n,d,255,8,minEight,8);if(!r.ok)return r;}
   if(n>=minSeven){const r=inducedPalette(n,d,255,8,minSeven,7);if(!r.ok)return r;}
   return q;
 }};
}
function run(n,limit=10000,minCover=6,cap=7,strong=true,minSeven=8,minEight=12){
 const table=strong?nineQuartetTable(gram):null;
 return graphOrbits(n,8,n).map((edges,i)=>({edges,i})).filter(v=>!coverAtMost(v.edges,minCover-1)).map(({edges,i})=>{
   const f=makeGrade(n,edges,cap,table,minSeven,minEight);
   return {i,edges,...decide(n,edges,f,limit)};
 });
}
module.exports={makeGrade,run};
if(require.main===module){
 const [n,limit,cover,cap,strong,minSeven,minEight]=process.argv.slice(2).map(Number);
 console.log(JSON.stringify(run(n,limit,cover,cap,strong===undefined||Boolean(strong),minSeven,minEight)));
}
