'use strict';
const {exact,smoothingProfile}=require('./verify_adaptive_unit_horizon.js');

function checkOverlap(heights, blockWidth) {
  const h=BigInt(heights.length*blockWidth);
  const profile=smoothingProfile(h,heights,heights.map(()=>2));
  const atoms=heights.flatMap(w=>Array(blockWidth).fill(BigInt(w)));
  for(let lag=0;lag<=atoms.length+1;lag++){
    let direct=0n, model=0n;
    for(let i=lag;i<atoms.length;i++)direct+=atoms[i]*atoms[i-lag];
    for(const piece of profile.pieces) {
      const k=BigInt(piece.length/blockWidth), overlap=BigInt(Math.max(0,piece.length-lag));
      if(piece.theta%(k*k))throw Error('invalid second difference');
      model+=piece.theta/(k*k)*overlap;
    }
    if(model!==direct)throw Error('step autocorrelation mismatch');
  }
}
for(const w of [[1],[2,1],[12,8,5,3]])for(const m of [1,2,7])checkOverlap(w,m);
const result=exact(75000,515,480,391,1000,2048,4,36,11,12,5,4,
                   {heights:[12,8,5,3],anchors:[247,310,355,391]});
if(!result.strict)throw Error('finite separation failed');
console.log(JSON.stringify(result,(_key,v)=>typeof v==='bigint'?String(v):v,2));
