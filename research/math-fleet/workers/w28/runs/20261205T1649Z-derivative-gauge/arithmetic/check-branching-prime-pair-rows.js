'use strict';
function run(){
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const ensure=(ok,msg)=>{if(!ok)throw Error(msg);};
  const isPrime=(n)=>{for(let z=2;z*z<=n;z++)if(n%z===0)return false;return n>=2;};
  const primes=[];for(let i=2;i<=401;i++)if(isPrime(i))primes.push(BigInt(i));
  const rows=[];const add=(a,b)=>{const d=gcd(a,b);rows.push([a/d,b/d]);};
  for(let q=5;q<=60;q++)for(const frac of [1,2,5,9])add(BigInt(10*q+frac),10n);
  for(let ri=3;ri<17;ri++)for(const pi of [ri+1,ri+3,ri+8,ri+15]){
    const r=primes[ri],p=primes[pi],s=r*p,t=r+p-1n;
    for(const m of [20n,100000000000n])add(s*m-1n,t*m); // positive near-exact rational
  }
  const counts={parameterRows:rows.length,testedPositivePairs:0,determinantPairs:0,
    regularGcdOne:0,cancelledGcdR:0,subunitFirstOffset:0,comparableFirstOffset:0,
    oversizedApproximation:0,rowsWithMultipleIncomparableFirstParents:0,
    dyadsWithMultipleFractions:0,positiveProgressionOffsetsOverOne:0};
  for(const [qn,qd] of rows){
    const found=new Set(),dyads=new Map(),fractions=new Set();
    const C=64n; let large=0;
    for(const r of primes){
      const un=r*qd-qn;if(un<=0n)continue;
      for(const p of primes){
        if(p<=r)continue;
        const n=r*p*qd-qn*(r+p-1n);
        if(n<=0n)continue;
        // u=un/qd, uv=n/qd, hence v=n/un.
        counts.testedPositivePairs++;
        const g=gcd(r*p,r+p-1n);
        ensure(g===(p%r===1n?r:1n),'actual progression cancellation');
        if(g===r && n>=un)counts.positiveProgressionOffsetsOverOne++;
        if(n*r*r>C*g*g*un)continue;
        counts.determinantPairs++;found.add(r.toString());
        const s=r*p/g,t=(r+p-1n)/g;
        const key=s+'/'+t;
        ensure(!fractions.has(key),'distinct ordered prime pairs');fractions.add(key);
        ensure(s*qd-qn*t>0n && n===g*(s*qd-qn*t),'reduced determinant');
        ensure(un*(r+p-1n)===r*(r-1n)*qd+n,'second exact determinant');
        if(un<qd){counts.subunitFirstOffset++;continue;}
        const an=g*qd,ad=n;
        if(g===r)counts.cancelledGcdR++;else counts.regularGcdOne++;
        if(2n*un>=qn)counts.comparableFirstOffset++;
        ensure(t*ad<=(C+C*C)*an,'t/a uniformly bounded');
        ensure(r*qd<=2n*qn+C*qd,'large-u ordering bound');
        ensure(p*qd*qd<=qn*qn+(C+1n)*qn*qd+C*qd*qd,'polynomial cap for p');
        const up=6n*(qn+(C+1n)*qd)**2n;
        ensure(t*qd*qd<up,'upper cutoff for all t');
        if(an*qd*qd>=ad*up){large++;counts.oversizedApproximation++;}
        let num=1n,den=1n,j=0;
        while(num*ad>an*den){den*=2n;j--;}
        while(2n*num*ad<=an*den){num*=2n;j++;}
        const n0=dyads.get(j)||{total:0,small:0};n0.total++;
        if(t*den<num)n0.small++;
        dyads.set(j,n0);
      }
    }
    if(found.size>1)counts.rowsWithMultipleIncomparableFirstParents++;
    ensure(large<=1,'single outlier');
    for(const cell of dyads.values()){
      ensure(cell.small<=1 && cell.total<=2+4*Number((C+C*C)**2n),'one-sided dyadic multiplicity');
      if(cell.total>1)counts.dyadsWithMultipleFractions++;
    }
  }
  for(const [k,v]of Object.entries(counts))ensure(v>0,'positive control '+k);
  return counts;
}
console.log(JSON.stringify(run(),null,2));
