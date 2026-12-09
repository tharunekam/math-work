'use strict';
const {graphOrbits,coverAtMost}=require('./diameter-blocks.cjs');
const {rangeProp,decide}=require('./branch-endpoints.cjs');
const {arbitraryPriority}=require('./primary-diameter-shell.cjs');
const {inducedPalette}=require('./thirteen-secondary-endpoints.cjs');
const {nineQuartetTable,nineQuartets,orderedBisectors}=require('./small-secondary-endpoints.cjs');
const {pathOrder}=require('../sparse-shell/diameter-path-order.js');
const {matchingDirectionOrder}=require('../sparse-shell/matching-direction-order.js');
const {gram,congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
function makeGrade(n,edges,table){
 const id=Array.from({length:n},()=>[]);let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=j++;
 const idx=edges.map(([a,b])=>id[a][b]),frame=congruentFrames(arg=>rangeProp(arg,8,7),8,9);
 const steps=[pathOrder(n,idx),matchingDirectionOrder(n,idx),orderedBisectors(n),nineQuartets(n,table,50)];
 return arg=>{let seed=arg.seed;for(;;){const r=frame({...arg,seed});if(!r.ok)return r;
  const d=r.domains;let changed=false;for(const step of steps){const q=step(d);if(!q.ok)return q;changed||=q.changed;}
  if(changed){seed=d;continue;}
  const q=inducedPalette(n,d,127,7,8,7);return q.ok?r:q;
 }};
}
function run(n,limit=3500){
 const table=nineQuartetTable(gram),rows=[];
 for(const [i,e]of graphOrbits(n,7,n).entries())if(!coverAtMost(e,3)&&coverAtMost(e,4)){
  rows.push({i,...decide(n,e,makeGrade(n,e,table),limit,arbitraryPriority(n,e))});
 }
 return rows;
}
module.exports={makeGrade,run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
