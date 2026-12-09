'use strict';
const {graphOrbits,coverAtMost} = require('./diameter-blocks.cjs');
const {primaryPenultimateFrequency} = require('./primary-penultimate-frequency.cjs');
function run() {
 const graphs=graphOrbits(12,9,11);
 const eligible=graphs.map((edges,i)=>coverAtMost(edges,4)?-1:i).filter(i=>i>=0);
 if(eligible.length!==340)throw Error('incorrect primary orbit count');
 let propagationChecks=0;
 const minimumHistogram={};
 const edge=Array.from({length:12},()=>[]);let serial=0;
 for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)edge[a][b]=edge[b][a]=serial++;
 for(const i of eligible) {
  const check=primaryPenultimateFrequency(12,graphs[i]);
  if(check.minimum<3||check.minimum>6)throw Error('incorrect guarded frequency bound '+i);
  minimumHistogram[check.minimum]=(minimumHistogram[check.minimum]||0)+1;
  const diameters=new Set(graphs[i].map(([a,b])=>edge[a][b]));
  const domains=Array(66).fill(127);
  for(const j of diameters)domains[j]=256;
  if(check(domains.slice()).ok)throw Error('zero-support palette accepted');
  const possible=domains.flatMap((_,j)=>diameters.has(j)?[]:[j]).slice(0,check.minimum);
  for(const j of possible)domains[j]=255;
  const verdict=check(domains);
  if(!verdict.ok||!verdict.changed||possible.some(j=>domains[j]!==128))throw Error('frequency support not propagated');
  propagationChecks++;
 }
 const withoutGuard=primaryPenultimateFrequency(12,[]);
 if(withoutGuard.minimum!==0||!withoutGuard(Array(66).fill(127)).ok)throw Error('unguarded frequency restriction');
 const host='235688653200235688653013478764023688860146787035688134670134023010';
 if(!primaryPenultimateFrequency(12,graphs[748])([...host].map(v=>1<<+v)).ok)throw Error('exact twelve-point host rejected');
 return {eligible:eligible.length,propagationChecks,minimumHistogram,missingGuardRetained:true,exactHostRetained:true,passed:true};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
