"use strict";
function cover(n,L,t,leaves,limit=1e6){
 const id=Array.from({length:n},(_,i)=>i),rhs=BigInt(L),factor=256n*BigInt(n)**2n;
 let pending=leaves.map((_,i)=>i),records=[],lowest=null;
 while(pending.length){if(records.length>=limit)throw Error('cover size');const i=pending[0],f=leaves[i],z=t.plane(f),rest=[],covered=[];let worst=null;
  for(const j of pending){const x=leaves[j];let low=BigInt(z.base);for(let d=1;d<n;d++)if(x[d]!==d)low+=BigInt(z.cost[d][x[d]]);
   if(factor*low<=rhs*1000000000n){rest.push(j);continue;}if(factor*z.lower(x)<=rhs*z.scale)throw Error('tangent agreement');covered.push(j);if(worst===null||low<worst)worst=low;
  }if(!covered.includes(i))throw Error('self tangent inconclusive for '+L+'/'+i+' '+f.filter((a,b)=>a!==b).length);records.push([i,covered.length,String(worst)]);if(lowest===null||worst<lowest)lowest=worst;pending=rest;
 }
 return {n,L,leaves:leaves.length,planes:records,minimumBillionths:lowest===null?null:String(lowest)};
}module.exports={cover};