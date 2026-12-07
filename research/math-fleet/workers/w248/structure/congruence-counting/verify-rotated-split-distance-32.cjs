'use strict';
const {rotatedCandidates}=require('./packed-primitive-rows.cjs'),{smallK,shortPowerLift,checkWord}=require('./verify-principal-and-cusp-through-50.cjs');
function verify(){const u=rotatedCandidates(31,1341);let count=0,volume=0,short=0;const levels=[];
 for(const [n,ks] of u.byLevel){let v=0,s=0;for(const k of ks){count++;if(smallK(n,k).diameterTooLarge){v++;continue;}
 const w=shortPowerLift(n,k,k);if(!w)throw Error('surviving rotated split '+[n,k]);checkWord(n,k,w);s++;}volume+=v;short+=s;levels.push([n,ks.length,v,s]);}
 if(u.rowCount!==4356618||u.H!==9403||u.matrices!==224822||count!==36112||volume!==0||short!==36112)throw Error('census');
 return {radius:31,rows:u.rowCount,height:u.H,tuples:u.matrices,levels,candidates:count,volume,short};
}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};
