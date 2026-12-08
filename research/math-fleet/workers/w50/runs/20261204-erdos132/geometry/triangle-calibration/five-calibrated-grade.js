'use strict';
const H=require('./three-old-subsets.js'),{census,inSector}=require('./subset-census.js'),{extend}=require('./eight-known.js'),{realRoots}=require('../five-chord/sturm.js'),{parse}=require('../five-chord/group-palettes.js');
function replay(){
 const input=H.pool(),fs=H.angles(input),q=census([],null,input);
 if(q.sets.length)throw Error('generic calibrated subset');
 const out=[],terminal=[];
 for(const f of fs){const F=parse(f);for(const t of realRoots(F)){
   if(!inSector(F,t))continue;
   const z=census(F,t,input),counts={};for(const r of z.sets)counts[r.colors.length]=(counts[r.colors.length]||0)+1;
   out.push([f,t.l,z.points.length,z.sets.length,counts]);
   if(!z.sets.length||f==='-1,5')continue;
   if(z.sets.some(r=>r.colors.length!==8))throw Error('palette not saturated');
   const lists=[...new Set(z.sets.map(r=>r.colors.join(',')))],bounds=lists.map(s=>extend(F,t,s.split(',').map(i=>z.labels[i])));
   terminal.push([f,z.sets.length,lists.length,bounds]);
 }}
 return {oldTriples:input.rows.length,genericNoncentral:input.generic.length,angleAtoms:fs.length,genericFiveSets:q.sets.length,realFibers:out,terminal};
}
module.exports={replay};
if(require.main===module){
 const r=replay(),actual=JSON.stringify(r),expected=JSON.stringify(require('./five-calibrated-receipt.json'));
 if(actual!==expected)throw Error('changed five-site receipt');
 console.log(actual);
}
