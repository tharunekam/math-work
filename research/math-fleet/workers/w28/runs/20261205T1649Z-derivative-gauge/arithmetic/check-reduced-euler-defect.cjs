"use strict";
function run() {
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  function ensure(ok,why){if(!ok)throw Error(why);}
  const P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47].map(BigInt);
  const counts={squarefree_odd_supports:0,noncyclic_supports:0,singletons:0,reduced_defect_tests:0,full_cancellation_corridors:0,finite_scale_identities:0,growth_threshold_examples:0};
  for(let mask=1;mask<1<<P.length;mask++) {
    const set=P.filter((_,i)=>mask>>i&1);
    const r=set[0],N=set.reduce((a,p)=>a*p,1n);
    const phi=set.reduce((a,p)=>a*(p-1n),1n);
    const C=set.slice(1).reduce((a,p)=>a*((p-1n)/2n),1n);
    const g=gcd(N,phi),t=N-phi,s=t/g,h=set.length,M=2n**BigInt(h);
    ensure(C%g===0n && 2n*N>=M*r*g && 2n*s>=M,"cancellation or reduced defect");
    counts.squarefree_odd_supports++;counts.reduced_defect_tests++;
    if(g>1n) counts.noncyclic_supports++;
    if(h===1) counts.singletons++;
    if(N<=2n*t)continue;
    for(const G of [...new Set([1n,g])])for(const scale of [1n,2n,4n]){
      // q=y−M G²/(scale*t²) and B=1. All arithmetic is exact.
      const qd=scale*t*t, qn=N*scale*t-M*G*G;
      if(qn<=2n*qd)continue;
      const u=qd,v=N*qd-qn*t; // raw a=u/v
      ensure(2n*G*u>=v && t*v<=M*G*G*u && 2n*t>=M*G,"window implications");
      ensure(N*u*qd===v*qd+qn*t*u,"time scale identity");
      counts.full_cancellation_corridors++;counts.finite_scale_identities++;
      if(g===G && g>1n && (g*g*u*v>0n) && g*(v*v)>=(v+g*u)**2n)counts.growth_threshold_examples++;
    }
  }
  return counts;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
