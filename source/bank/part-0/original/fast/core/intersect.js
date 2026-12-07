'use strict';
function intersect(local,spectral){
 const L=spectral.L;if(local.n!==47||spectral.n!==47||local.L!==L||spectral.goal!=='1193443547836')throw Error('different shell');
 const g=1193443547836n,unresolved=[];let at=0;for(const [i,row]of spectral.entries.entries()){
 if(row.i!==i)throw Error('coarse index');for(const [a,b,v,,pass]of row.cells){if(a!==at||b<=a||pass!==(BigInt(v)*100000n>g))throw Error('variance ledger');at=b;if(!pass)unresolved.push([a,b]);}}if(at!==696553)throw Error('domain');
 const cuts=[];for(const old of local.cuts){if(old[6])continue;for(const [a,b]of unresolved){const low=Math.max(a,old[0]),hi=Math.min(b,old[1]);if(low>hi)continue;
 // A point can be covered by either closed neighboring interval. Keeping
 // point intersections in the residual costs no incorrect pruning.
 cuts.push([low,hi,...old.slice(2)]);}}
 return {...local,cuts};
}
module.exports={intersect};