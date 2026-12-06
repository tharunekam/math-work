'use strict';
function audit() {
  // Exponents are in units of 1/1000; record residuals with all denominators cleared.
  const gates={
    separationFromStopping:30000-43*690,
    coarsePnt:43*680-30*973,
    ramareRange:3*680-2*1010,
    lowFrequencyDecay:400*(973-970)-970,
    integratedFourierSaving:14*(970-690)-4*970,
    logarithmicPhaseApproximation:2*680-1010,
    collisionSavingAtSecondPower:4*680-2*(1010-690)
  };
  if(Object.values(gates).some(x=>x<=0)) throw Error('exponent margin');
  const f=(n,k)=>{let p=1n;for(let i=0;i<k;i++)p*=BigInt(n-i);return p;};
  function distinctSum(odds,k) {
    const common=odds.reduce((p,[,d])=>p*d,1n);
    const integers=odds.map(([v,d])=>v*(common/d));
    const e=[1n];
    for(let j=1;j<=k;j++) {
      let n=0n;
      for(let h=1;h<=j;h++) {
        const power=integers.reduce((s,x)=>s+x**BigInt(h),0n);
        n+= (h%2?1n:-1n)*e[j-h]*power;
      }
      if(n%BigInt(j)) throw Error('Newton integrality');
      e.push(n/BigInt(j));
    }
    return [f(k,k)*e[k],common**BigInt(k)];
  }
  let checks=0, outcomes=0;
  const primes=[3,5,7,11,13,17,19,23,29,31];
  for(let seed=0;seed<8;seed++) {
    const s=primes.map((p,i)=>BigInt(((i*11+seed*3)>>(i%3))%2?-1:1));
    const v=primes.map((p,i)=>[s[i],BigInt(p-1)+s[i]]);
    const characteristic=v.reduce((a,[,d])=>a*d,1n);
    const table=Array.from({length:7},()=>Array(5).fill(0n));
    for(let mask=0;mask<1<<primes.length;mask++) {
      let w=1n, n=0, m=0;
      primes.forEach((p,i)=>{if(mask&(1<<i)){w*=s[i];if(i<6)n++;else m++;}else w*=BigInt(p-1);});
      table[n][m]+=w;outcomes++;
    }
    for(let k=0;k<=6;k++)for(let l=0;l<=4;l++) {
      let direct=0n;
      table.forEach((row,n)=>row.forEach((v,m)=>{if(n>=k && m>=l) direct+=v*f(n,k)*f(m,l);}));
      const [a,b]=distinctSum(v.slice(0,6),k), [c,d]=distinctSum(v.slice(6),l);
      if(direct*b*d!==characteristic*a*c) throw Error('mixed Fourier factorization');
      checks++;
    }
  }
  // Exact integer comparison of first-moment and integrated-decay thresholds.
  const successes=[];
  for(let k=1;k<=30;k++) if(k*(970-690)>4*970)successes.push(k);
  if(successes[0]!==14) throw Error('cutoff');
  const lambda=Math.log(69/68);
  let term=Math.exp(-lambda), tail=0;
  for(let k=1;k<=40;k++) {term*=lambda/k;if(k>=14)tail+=term;}
  return {gates,smallestOrderForThisIntegral:successes[0],finiteBernoulliOutcomes:outcomes,exactMixedFactorialIdentities:checks,poissonBandMean:lambda,approximateVoidAndDenseProbability:(30/43)*tail,approximateEntropyCorrection:(213/25)*(30/43)*tail,rootLeanVerdict:null};
}
module.exports={audit};
if(require.main===module) console.log(JSON.stringify(audit(),null,2));
