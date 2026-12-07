'use strict';
function reachable(n,L,natural,originalDP) {
  const N=BigInt(n),unit=10n**12n,mu=10n**6n,w=natural.scale.map(BigInt),scale=require('./template/components/scale').verifyScale(natural);
  if(natural.n!==n||w.length!==n)throw Error('dimension');
  const cap=BigInt(scale.pairHiTrillionths),den=N*N*unit**6n;
  const upper=Array(n).fill(0n);
  for(let d=1;d<n;d++){
    let t=0n;
    for(let i=0;i+d<n;i++)t+=(w[i]*w[i+d])**2n;
    upper[d]=(2n*mu*t*cap**2n+den-1n)/den;
  }
  const value=originalDP.maximize(n,L,[(i,j)=>upper[i]*BigInt(i-j)**2n]);
  const top=value.best[0];return {order:n,L,denominator:L,numerator:String(top),inclusiveCeiling:Number((top+BigInt(L)-1n)/BigInt(L)),weightUpper:upper.map(String),states:value.stats.states,transitions:value.stats.transitions};
}
module.exports={reachable};