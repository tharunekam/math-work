'use strict';
function applyOne(n,L,plane,words,live){
 const left=256n*BigInt(n)**2n,right=BigInt(L)*1000000000n;let minimum=null;const next=[];
 for(const ix of live){const f=words[ix];let v=plane.base;for(let d=1;d<n;d++)if(f[d]!==d){v+=plane.cost[d][f[d]];if(!Number.isSafeInteger(v))throw Error('integer overflow');}if(BigInt(v)*left>right){if(minimum===null||v<minimum)minimum=v;}else next.push(ix);}
 return {next,minimum,count:live.length-next.length};
}
module.exports={applyOne};