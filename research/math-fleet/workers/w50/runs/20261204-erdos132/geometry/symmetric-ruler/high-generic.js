'use strict';
const G=require('./high-linear-sections.js');
function genericHigh(){
 // Every nonzero rank or label-separation minor needed to carry a word to this
 // integer step has coefficient 1-norm less than 6,000,001.
 const T=1n<<32n,rows=[];
 for(const z of G.charts(T)){
  const a=G.catalogue(z),strongLines=a.lines.filter(r=>r.words.length+a.free.length>=3);
  if(a.free.length>=3||strongLines.length)throw Error('generic rank-deficient host');
  let eligible=0,maxInternal=0,checks=0;
  for(const p of a.points){const r=G.paletteGrade(z,p);if(r.orbits>=3)eligible++;maxInternal=Math.max(maxInternal,r.internal);if(r.internal>=9)checks++;if(r.hit)throw Error('unresolved generic nine-site graph');}
  if(checks!==0)throw Error("a higher-degree cross-pair test is needed");
  rows.push({name:z.name,free:a.free.length,lines:a.lines.length,points:a.points.length,eligible,maxInternal,checks});
 }
 return {T:String(T),degreeBound:16,rows};
}
if(require.main===module)console.log(JSON.stringify(genericHigh(),null,2));
module.exports={genericHigh};