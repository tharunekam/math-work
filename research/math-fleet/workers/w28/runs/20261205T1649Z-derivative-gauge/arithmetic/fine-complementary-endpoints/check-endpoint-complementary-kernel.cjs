'use strict';
// Finite products retain atoms. The checker keeps the original strict endpoints.
const primes=[23,29,31,37,41,43,47,53,59,61,67,71];
const P=primes.reduce((u,p)=>u*BigInt(p),1n), early=[3,5,7,11], kind=3;
const nbit=m=>m?1+nbit(m&(m-1)):0;
function choose(n,r) {
  if(r<0||r>n)return 0n;
  let z=1n; for(let i=0;i<r;i++) z=z*BigInt(n-i)/BigInt(i+1); return z;
}
function table(ps) {
  return Array.from({length:2**ps.length},(_,m)=>{
    let num=1n,den=1n,w=1n,rec=0n;
    ps.forEach((pp,i)=>{const p=BigInt(pp);
      if(m&(1<<i)){num*=p-1n;den*=p;rec+=P/p;} else w*=p-1n;
    });
    return {m,num,den,w,rec};
  });
}
const lt=table(primes), er=table(early);
function check(ok,message){if(!ok)throw Error(message);}
let cdfTests=0,nearEvents=0,farEvents=0,closedAtoms=0; let checksum=0n;
for(let q=20;q<=110;q++) {
  const Q=BigInt(q); let lower=0n,empty=0n,upper=0n,fail=0n;
  for(const f of lt) {
    const lowerLoss=Q*(f.den-f.num),closed=lowerLoss===f.den;
    const noSmall=primes.every((p,i)=>p>q||!(f.m&(1<<i)));
    if(lowerLoss<f.den) lower+=f.w;
    if(noSmall)empty+=f.w;
    if(closed)closedAtoms++;
    if(noSmall && Q*f.rec>=P) {
      upper+=f.w; const near=primes.findIndex((p,i)=>p<=2*q&&(f.m&(1<<i)));
      if(near<0){
        let square=0n;
        primes.forEach((p,i)=>{if(f.m&(1<<i))square+=(Q*(P/BigInt(p)))**2n;});
        check(2n*((Q*f.rec)**2n-square)>=P**2n,'far second factorial bound');farEvents++;
      }else{
        const v=P/BigInt(primes[near]);
        check(Q*(f.rec-v)>=P-Q*v,'near remaining reciprocal threshold');nearEvents++;
      }
    }
    if(noSmall && lowerLoss>=f.den)fail+=f.w;
    if(!noSmall)check(lowerLoss>=f.den,'sharp mark exclusion');
  }
  check(empty-lower===fail && fail<=upper,'CDF exact upper/lower');
  checksum+=Q*(empty-lower); cdfTests++;
}
let windows=0,discardedForces=0,endpointAtoms=0,positiveInner=0,positiveOuter=0;
let fineChecksum=0n;const scale=10000n,h=30n;
for(const e of er) {
  // Fine thresholds around this specific early ratio, including exact rational equalities.
  // Express x/h using denominator e.den*scale so both endpoints are evaluated exactly.
  for(const s of [0,1,15,29,30,31,45,59,60,61,68,75,80,90,100,110,125]) {
    const a=BigInt(s),lo=e.num*scale-(a-h)*e.den, hi=e.num*scale-(a-2n*h)*e.den;
    const qNum=e.num*scale, qDen=(a-h)*e.den;
    if(qDen<=0n || qNum<=31n*qDen)continue;
    const n=nbit(e.m); let direct=0n,corrected=0n,ord=0n,large=0n,tiny=0n,atBottom=0n;
    for(const f of lt) {
      const hitNum=e.num*scale*f.num, low=lo*f.den, high=hi*f.den;
      const hit=low<hitNum && hitNum<high;
      const allowed=(f.den-f.num)*qNum<qDen*f.den;
      const botDen=(a-2n*h)*e.den;
      if(hitNum===low || hitNum===high)endpointAtoms++;
      if(allowed)large+=f.w;
      if(botDen>0n && (f.den-f.num)*qNum<=botDen*f.den)tiny+=f.w;
      if(botDen===0n && f.num===f.den)atBottom+=f.w;
      if(hit)ord+=f.w;
      for(let lateSet=0;lateSet<8;lateSet++){
        const r=nbit(lateSet),coeff=choose(n,kind-r);
        if(!coeff || (f.m&lateSet)!==lateSet)continue;
        if(hit && r)throw Error('forced late survived');
        if(r && !hit)discardedForces++;
        if(hit)direct+=coeff*f.w;
      }
    }
    corrected=choose(n,kind)*(large-tiny-atBottom);
    check(ord===large-tiny-atBottom && corrected===direct,'finite atom-corrected cutoff identity');
    if(direct && a<=2n*h)positiveInner++;
    if(direct && a>2n*h)positiveOuter++;
    fineChecksum+=BigInt(++windows)*direct;
  }
}
check(positiveInner && positiveOuter && endpointAtoms && closedAtoms && nearEvents && farEvents,'coverage');
const out={lateWords:lt.length,cdfTests,nearEvents,farEvents,closedAtoms,windows,discardedForces,
  endpointAtoms,positiveInner,positiveOuter,cdfChecksum:String(checksum),fineChecksum:String(fineChecksum)};
console.log(JSON.stringify(out,null,2));
