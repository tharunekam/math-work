"use strict";
// Exact counts use integers throughout the finite checks. Normalized
// asymptotic comparisons in the experiment table are floating point.
function gcd(a,b) {
  while (b !== 0) [a,b] = [b,a%b];
  return a;
}
function rows(n,s) {
  const out = [], H = 2*n-s;
  for(let d=Math.floor(H/2)+1; d<n; ++d)
    for(let e=d+1; e<=n; ++e) {
      const g=gcd(d,e);
      const period=(d/g)*e;
      if(!Number.isSafeInteger(period)) throw Error("period overflow");
      out.push({d,e,g,period,w:2*d-H});
    }
  return out;
}
// Count integers x in [A,A+M) in the residue interval [-d,d-H).
// For any integer t, prefix(t+1)-prefix(t) is its event indicator.
function windowCount(row,H,A,M) {
  const {d,period,w}=row;
  function prefix(t) {
    const z=t+d, k=Math.floor(z/period);
    return k*w+Math.min(z-k*period,w);
  }
  return prefix(A+M)-prefix(A);
}
function measured(n,s,A,M) {
  const H=2*n-s, rr=rows(n,s);
  let weighted=0, volume=0, count=0;
  for(const r of rr) {
    volume+=r.w;
    weighted+=r.w/r.period;
    count+=windowCount(r,H,A,M);
  }
  if(!Number.isSafeInteger(volume)||!Number.isSafeInteger(count))
    throw Error("integer count overflow");
  return {periodMean:weighted,windowTotal:count,volume};
}
function actual(n,H,X) {
  const hits = new Map();
  for(let d=1; d<=n; ++d) {
    const first=(Math.floor(X/d)+1)*d-X;
    if(first<=H && first+d>H) hits.set(first,(hits.get(first)||0)+1);
  }
  let k=0;
  for(const v of hits.values()) k+=v*(v-1)/2;
  return k;
}
function verify() {
  let windows=0, periodChecks=0, integerShifts=0;
  for(let n=3; n<=19; ++n) for(let s=1; s<=n; ++s) {
    const H=2*n-s, rr=rows(n,s), u=measured(n,s,0,1);
    for(const A of [-2*n,-n,-2,0,1,n,2*n+3]) for(const M of [1,3,n,2*n+1]) {
      const observed=measured(n,s,A,M);
      let actualCount=0;
      for(let j=0;j<M;++j) actualCount+=actual(n,H,A+j);
      if(actualCount!==observed.windowTotal) throw Error("direct count mismatch");
      if(Math.abs(actualCount-M*u.periodMean)>u.volume+1e-7) throw Error("discrepancy");
      ++windows;
    }
    let L=1;
    for(const r of rr) {
      L=L/gcd(L,r.period)*r.period;
      if(L>32000) break;
    }
    if(L<=32000) {
      let sum=0;
      for(let X=0;X<L;++X) sum+=actual(n,H,X);
      // Scale each rational summand to its exact integer numerator.
      const predicted=rr.reduce((a,r)=>a+(L/r.period)*r.w,0);
      if(predicted!==sum) throw Error("full-period mismatch");
      ++periodChecks;integerShifts+=L;
    }
  }
  return {windows,periodChecks,integerShifts};
}
function experiment(n,s) {
  const H=2*n-s, M=Math.floor(n*n/Math.log(s)), rr=rows(n,s);
  let mu=0, w=0, c=0, small=0;
  for(const r of rr) {
    mu+=r.w/r.period; w+=r.w; c+=windowCount(r,H,-n,M);
    if(r.g<=Math.sqrt(s)) small+=r.w/r.period;
  }
  return {n,s,rows:rr.length,periodMean:mu,
    meanOverLeading:mu/(s**3*Math.log(s)/(4*Math.PI**2*n*n)),
    pairMassAtGcdAtMostSqrtS:small/mu,
    alignedLength:M,observedDeviationOverMaximum:(c-M*mu)/w};
}
function main() {
  return {finite:verify(),comparisons:[[97,31],[251,61],[997,127],
    [10007,401],[50021,801],[100003,1201]].map(p=>experiment(...p))};
}
if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={rows,windowCount,measured,actual,verify};
