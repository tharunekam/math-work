'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {rangeProp,decide}=require('./branch-endpoints.cjs');
const {inducedPalette}=require('./thirteen-secondary-endpoints.cjs');
const {nineQuartetTable,nineQuartets,orderedBisectors}=require('./small-secondary-endpoints.cjs');
const {gram,congruentFrames}=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const {pathOrder}=require('../sparse-shell/diameter-path-order.js');
const {matchingDirectionOrder}=require('../sparse-shell/matching-direction-order.js');

function arbitraryPriority(n,edges){
 const deg=Array(n).fill(0);for(const [a,b]of edges){deg[a]++;deg[b]++;}
 let chosen=[],score=-1;
 function visit(i,mask,mate,wt){if(mate.length+edges.length-i<chosen.length)return;
  if(i===edges.length){if(mate.length>chosen.length||(mate.length===chosen.length&&wt>score)){chosen=mate.slice();score=wt;}return;}
  const [a,b]=edges[i],bits=(1<<a)|(1<<b);
  if(!(mask&bits)){mate.push(edges[i]);visit(i+1,mask|bits,mate,wt+deg[a]+deg[b]);mate.pop();}visit(i+1,mask,mate,wt);
 }
 visit(0,0,[],0);
 const list=chosen.slice().sort((x,y)=>deg[y[0]]+deg[y[1]]-deg[x[0]]-deg[x[1]]);
 const order=[];for(const [a,b] of list)order.push(a,b);
 for(let i=0;i<n;i++)if(!order.includes(i))order.push(i);
 const r=[];let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  const x=order.indexOf(a),y=order.indexOf(b),l=Math.min(x,y),h=Math.max(x,y);
  r.push([Math.floor(h/2)*n*n+Math.floor(l/2)*4+2*(x%2)+(y%2),e++]);
 }
 return r.sort((a,b)=>a[0]-b[0]).map(x=>x[1]);
}
function gradeFor(n,edges,table){
 const id=Array.from({length:n},()=>[]);let e=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=e++;
 const idx=edges.map(([a,b])=>id[a][b]),frame=congruentFrames(arg=>rangeProp(arg,10,9),10,9);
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
function run(n=14,part=0,parts=1,limit=12000){
 const table=nineQuartetTable(gram),graphs=graphOrbits(n,9,11),rows=[];
 for(let i=part;i<graphs.length;i+=parts){const e=graphs[i],grade=gradeFor(n,e,table);
  rows.push({i,...decide(n,e,grade,limit,arbitraryPriority(n,e))});
 }
 return rows;
}
module.exports={gradeFor,arbitraryPriority,run};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
