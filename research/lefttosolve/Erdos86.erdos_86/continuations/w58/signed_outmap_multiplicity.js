"use strict";

// Exact integer control of signed outmap fibers. No logarithms or rounding
// enter these tests; zero to the zeroth power is interpreted as one.
function check(ok, label) { if (!ok) throw new Error(label); }
function pop(x) { let n=0; for(; x; x &= x-1) n++; return n; }
function power(a,b) { return BigInt(a) ** BigInt(b); }
function graph(n, mask) {
  const N=1<<n, flags=Array.from({length:N},()=>Array(n));
  let id=0;
  for(let i=0;i<n;i++) for(let x=0;x<N;x++) if(!(x>>i&1)) {
    flags[x][i]=flags[x^(1<<i)][i]=Number(mask>>BigInt(id)&1n);
    id++;
  }
  const out=flags.map((row,x)=>row.reduce((v,r,i)=>v|((r^(pop(x)%2))<<i),0));
  return {flags,out};
}
function audit(n,flags,out) {
  const N=1<<n, signed=Array(N).fill(0), means=Array(n).fill(0);
  for(let x=0;x<N;x++) {
    signed[out[x]]+=pop(x)%2 ? -1 : 1;
    for(let i=0;i<n;i++) means[i]+=2*flags[x][i]-1;
  }
  const A=signed.reduce((s,z)=>s+Math.abs(z),0);
  const L=Math.max(...signed.map(Math.abs));
  const folded=Array.from({length:N},(_,y)=>Math.max(0,signed[y])+Math.max(0,-signed[(N-1)^y]));
  check(folded.reduce((s,z)=>s+z,0)===A && folded.every(z=>z<=2*L),"folded mass");
  for(let i=0;i<n;i++){
    const fromOutput=folded.reduce((s,c,y)=>s+c*(2*(y>>i&1)-1),0);
    check(fromOutput===means[i],"signed first moment");
  }
  const total=means.reduce((a,b)=>a+b,0);
  for(let h=1;h<n;h++) for(let cutoff=0;cutoff<=L;cutoff++){
    let aligned=0,count=0;
    for(let y=0;y<N;y++){
      const score=2*pop(y)-n;
      if(Math.abs(score)>=h)count++;
      if(Math.abs(signed[y])>cutoff && Math.sign(signed[y])*score>=h)aligned+=Math.abs(signed[y]);
    }
    check((n-h)*(aligned+cutoff*count)>=total-h*A,"aligned heavy multiplicity tail");
    signedTailChecks++;
  }
  if(A===0) { check(means.every(m=>m===0),"balanced fibers"); return {A,L}; }
  let left=1n;
  for(const m of means) left*=power(A+m,A+m)*power(A-m,A-m);
  const right=power(A,2*A*(n-1))*power(2*L*N,2*A);
  check(left<=right,"integer form of entropy bound");
  return {A,L};
}
const byDimension=[];
let weightedOrderBounds=0, achievedWeightedMaxima=0, signedTailChecks=0, missingScoreBounds=0, cornerMoments=0;
let jointLawBounds=0, jointLawEqualities=0, oddUniformGraphMaxima=0;
for(let n=1;n<=3;n++) {
  const E=n*(1<<(n-1)),count=2**E;
  let balanced=0,free=0;
  const prices=Array.from({length:3**n},(_,t)=>Array.from({length:n},(_,i)=>Math.floor(t/3**i)%3-1));
  const ordered=prices.map(a=>Array.from({length:1<<n},(_,y)=>Math.abs(a.reduce((s,w,i)=>s+w*(2*(y>>i&1)-1),0))).sort((a,b)=>b-a));
  const maxima=prices.map(()=>-Infinity);
  for(let m=0;m<count;m++){
    const {flags,out}=graph(n,BigInt(m)),{A,L}=audit(n,flags,out);
    if(A===0)balanced++;
    let squareFree=true;
    for(let x=0;x<(1<<n);x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      if(flags[x][i]&&flags[x][j]&&flags[x^(1<<i)][j]&&flags[x^(1<<j)][i])squareFree=false;
    }
    if(squareFree)free++;
    const occupied = new Set(out);
    const missing = (1 << n) - occupied.size;
    const fiberSizes = Array(1 << n).fill(0);
    for (const y of out) fiberSizes[y]++;
    check(out.filter(y => fiberSizes[y] > 1).length <= 2*missing, "colliding inputs");
    for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) {
      let geomMoment=0;
      for (let x=0; x<(1<<n); x++) {
        if ((x>>i&1) || (x>>j&1)) continue;
        const a=flags[x][i], b=flags[x][j], c=flags[x^(1<<j)][i], d=flags[x^(1<<i)][j];
        const count=a+b+c+d;
        if (count===0 || count===4) geomMoment+=4;
        else if (count===2 && (a*c+b*d)) geomMoment-=4;
      }
      const outputMoment=out.reduce((z,y)=>z+(2*(y>>i&1)-1)*(2*(y>>j&1)-1),0);
      check(geomMoment===outputMoment && Math.abs(geomMoment)<=2*missing, "corner moment");
      cornerMoments++;
    }
    const rows=Array.from({length:n},(_,i)=>flags.reduce((s,v)=>s+2*v[i]-1,0));
    for(let j=0;j<prices.length;j++){
      const score=prices[j].reduce((s,w,i)=>s+w*rows[i],0);
      let mass=A,bound=0;
      for(const v of ordered[j]){const take=Math.min(mass,L);bound+=take*v;mass-=take;}
      check(mass===0 && score<=bound,"signed-mass ordered capacity");weightedOrderBounds++;
      if (L<=1) {
        const N=1<<n;
        // Encode (negative shore, retained-axis mask) by shore*N + mask.
        const observed=Array(2*N).fill(0), reference=Array(2*N).fill(0);
        const value=Array.from({length:N},(_,y)=>prices[j].reduce(
          (v,w,i)=>v+w*(2*(y>>i&1)-1),0));
        let unrepresented=0;
        for (let x=0;x<N;x++) {
          const shore=pop(x)%2;
          const retained=flags[x].reduce((bits,bit,i)=>bits|(bit<<i),0);
          observed[shore*N+retained]++;
        }
        for (let y=0;y<N;y++) {
          const shore=value[y]<0?1:0;
          const key=shore*N+(y^(shore?N-1:0));
          check(reference[key]===0,"injectivity of prescribed joint outcome");
          reference[key]=1;
          if (!observed[key]) unrepresented++;
        }
        const variation2=observed.reduce((v,k,i)=>v+Math.abs(k-reference[i]),0);
        check(variation2===2*unrepresented,"counting joint total variation");
        const deficit=ordered[j].reduce((s,t)=>s+t,0)-score;
        for (let t=1;t<=n+1;t++) {
          check(t*(missing-ordered[j].filter(v=>v<t).length)<=deficit, "omitted score mass");
          missingScoreBounds++;
          check(t*(unrepresented-ordered[j].filter(v=>v<t).length)<=deficit,"joint-law stability");
          jointLawBounds++;
        }
        if (!deficit && value.every(t=>t!==0)) {
          for (let y=0;y<N;y++) {
            const target=value[y]>0?1:0;
            check(observed[y]===target && observed[N+y]===target, "both shores realize the positive halfspace");
          }
          jointLawEqualities++;
          if (squareFree && n%2===1 && prices[j].every(w=>w===1)) {
            const central=Array.from({length:1<<(n-1)},(_,x)=>pop(x)===(n-1)/2?1:0).reduce((a,b)=>a+b,0);
            check(rows.every(total=>total===2*central),"uniform odd maximizing direction counts");
            oddUniformGraphMaxima++;
          }
        }
      }
      if(squareFree && L<=1)maxima[j]=Math.max(maxima[j],score);
    }
  }
  for(let j=0;j<prices.length;j++){
    check(maxima[j]===ordered[j].reduce((a,b)=>a+b,0),"exact signed-fiber maximum");
    achievedWeightedMaxima++;
  }
  byDimension.push({dimension:n,allGraphs:count,squareFree:free,allSignedFibersBalanced:balanced});
}
const blockExamples=[];
for(const n of [3,6,9,12]){
  const N=1<<n, out=Array(N), flags=Array.from({length:N},()=>Array(n));
  const counts=new Map(), signed=new Map();
  for(let x=0;x<N;x++){
    let y=0;const parity=pop(x)%2;
    for(let i=0;i<n;i++){
      const next=i%3===2?i-2:i+1;
      const bit=(x>>i&1)^(x>>next&1);
      y|=bit<<i;flags[x][i]=bit^parity;
    }
    out[x]=y;counts.set(y,(counts.get(y)||0)+1);signed.set(y,(signed.get(y)||0)+(parity?-1:1));
  }
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    check(!(flags[x][i]&&flags[x][j]&&flags[x^(1<<i)][j]&&flags[x^(1<<j)][i]),"square in block example");
    check(flags[x][i]===flags[x^(1<<i)][i],"edge mismatch");
  }
  check([...counts.values()].every(c=>c===2**(n/3)) && [...signed.values()].every(t=>t===0),"block fibers");
  blockExamples.push({dimension:n,occupiedPatterns:counts.size,multiplicity:2**(n/3),signedImbalance:0});
}
console.log(JSON.stringify({byDimension,blockExamples,weightedOrderBounds,achievedWeightedMaxima,signedTailChecks,missingScoreBounds,cornerMoments,jointLawBounds,jointLawEqualities,oddUniformGraphMaxima,kernelChecked:false},null,2));
