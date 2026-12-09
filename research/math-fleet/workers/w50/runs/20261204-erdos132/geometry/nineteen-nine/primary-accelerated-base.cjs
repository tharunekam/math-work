'use strict';
const {rangeProp}=require('./fast-range-prop.cjs'),{congruentFrames}=require('./fast-congruent-frames.cjs'),{pathOrder}=require('../sparse-shell/diameter-path-order.js'),{matchingDirectionOrder}=require('../sparse-shell/matching-direction-order.js'),{nineQuartets,orderedBisectors}=require('./small-secondary-endpoints.cjs'),{inducedPalette}=require('./thirteen-secondary-endpoints.cjs');
function gradeFor(n,edges,table,range=rangeProp){
 const id=Array.from({length:n},()=>[]);let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=e++;
 const idx=edges.map(([a,b])=>id[a][b]),frame=congruentFrames(arg=>range(arg,10,9),10,9,n===12);
 const steps=[pathOrder(n,idx),matchingDirectionOrder(n,idx,9),orderedBisectors(n),nineQuartets(n,table,40)];
 return arg=>{let seed=arg.seed;
  for(;;){const q=frame({...arg,seed});if(!q.ok)return q;const d=q.domains;let changed=false;
   for(const step of steps){const r=step(d);if(!r.ok)return r;changed||=r.changed;}
   if(changed){seed=d;continue;}
   if(n>=12){const r=inducedPalette(n,d,511,9,12,8);if(!r.ok)return r;}
   const r=inducedPalette(n,d,511,9,8,7);return r.ok?q:r;
  }
 };
}

module.exports={gradeFor};