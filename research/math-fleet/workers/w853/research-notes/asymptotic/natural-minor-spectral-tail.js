'use strict';
// Control the largest covariance eigenvalue separately in the Gaussian tail.
function bound({n,r,cut,A,stats,op,four,sig,q,add,sub,mul,div,power,le,sqrtup,expup}) {
  const first=cut+1, unit=q(1,1000000000), fourthLo=q(stats.fourthTraceLowerUnits,100000);
  if(!le(fourthLo,four)||!le(0,fourthLo))throw Error('invalid fourth-trace interval');
  function lowerRoot(x){return sub(sqrtup(x),unit);}
  let floorSquare=div(fourthLo,sig);
  const discriminant=sub(mul(2,fourthLo),power(sig,2));
  if(le(0,discriminant)&&!le(floorSquare,div(sig,2))){
    const improved=div(add(sig,lowerRoot(discriminant)),2);
    if(le(floorSquare,improved))floorSquare=improved;
  }
  const leading=lowerRoot(floorSquare);
  if(le(leading,0))return undefined;
  const other=sqrtup(sub(sig,power(leading,2)));
  const parameters=r===0?[q(0)]:[q(1,2),q(3,4),q(1),q(5,4),q(3,2),q(7,4),q(2)].filter(x=>le(x,r));
  let best;
  for(const alpha of parameters){
    const gain=r===0?q(0):div(mul(r,sub(div(r,alpha),1)),n);
    const top=add(op,gain),second=add(other,gain);
    if(le(top,second))continue;
    const ratio=mul(q(n,n-r),top),decay=mul(ratio,sqrtup(q(first+1,first)));
    if(le(1,decay))continue;
    const residualTrace=sub(add(1,gain),leading);
    const residualSquare=sub(add(sig,add(mul(2,op,gain),power(gain,2))),power(leading,2));
    const logTail=add(div(residualTrace,top),div(residualSquare,mul(2,top,sub(top,second))));
    const [ep,eq]=add(alpha,logTail),rounded=q((ep*1000000n+eq-1n)/eq,1000000n);
    if(!le(rounded,16))continue;
    const pref=expup(rounded,32);
    const estimate=div(mul(A[r],q(272,100),pref,sqrtup(first),power(ratio,first)),sub(1,decay));
    if(best===undefined||le(estimate,best))best=estimate;
  }
  return best;
}
module.exports={bound};
