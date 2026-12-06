import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

function primesBelow(limit) {
  const composite = new Uint8Array(limit);
  const primes = [];
  for (let p=2; p<limit; p++) {
    if (composite[p]) continue;
    primes.push(p);
    for (let k=p*p; k<limit; k+=p) composite[k]=1;
  }
  return primes;
}

// Sliding histograms use absolute positions; relative coordinates just
// permute the bins and preserve the maximum.
export function alignedBound(width,limit,small) {
  const primes = primesBelow(limit);
  assert.deepEqual(primes.slice(0,small.length),small);
  const period = small.reduce((product,p)=>product*p,1);
  const good = new Uint8Array(period+width).fill(1);
  for (const p of small) {
    for (let i=0; i<good.length; i+=p) good[i]=0;
  }

  const lower = new Int32Array(period);
  let survivors = 0;
  for (let i=0; i<width; i++) survivors+=good[i];
  for (let start=0; start<period; start++) {
    lower[start]=survivors;
    survivors+=good[start+width]-good[start];
  }

  const otherPrimes = primes.slice(small.length);
  for (const p of otherPrimes) {
    const bins = new Int32Array(p);
    const frequency = new Int32Array(Math.ceil(width/p)+2);
    for (let i=0; i<width; i++) bins[i%p]+=good[i];
    let largest = 0;
    for (const size of bins) {
      frequency[size]++;
      largest=Math.max(largest,size);
    }

    let departing = 0;
    let arriving = width%p;
    for (let start=0; start<period; start++) {
      lower[start]-=largest;
      if (good[start]) {
        const size=bins[departing]--;
        frequency[size]--;
        frequency[size-1]++;
        if (size===largest && frequency[size]===0) largest--;
      }
      if (good[start+width]) {
        const size=bins[arriving]++;
        frequency[size]--;
        frequency[size+1]++;
        largest=Math.max(largest,size+1);
      }
      if (++departing===p) departing=0;
      if (++arriving===p) arriving=0;
    }
  }

  let minimum=Infinity, maximum=-Infinity, worstStart=0;
  for (let s=0; s<period; s++) {
    if (lower[s]<minimum) { minimum=lower[s]; worstStart=s; }
    maximum=Math.max(maximum,lower[s]);
  }
  return {width,limit,small,period,otherPrimes:otherPrimes.length,minimum,maximum,worstStart};
}

// Independent direct count in a single window, in relative coordinates.
export function checkWindow(start,width,limit,small) {
  const survivors = [];
  for (let j=0; j<width; j++) {
    if (small.every(p=>(start+j)%p!==0)) survivors.push(j);
  }
  let exclusions=0;
  for (const p of primesBelow(limit).slice(small.length)) {
    const bins=new Int32Array(p);
    for (const j of survivors) bins[j%p]++;
    exclusions+=Math.max(...bins);
  }
  return {start,survivors:survivors.length,exclusions,lower:survivors.length-exclusions};
}

export function verifyAlignedCertificate() {
  const small=primesBelow(20), width=24576, limit=1549;
  const audit=alignedBound(width,limit,small);
  assert.equal(audit.period,9699690);
  assert.equal(audit.otherPrimes,235);
  assert.deepEqual([audit.minimum,audit.maximum,audit.worstStart],[21,97,5712]);
  const starts=[0,1,5712,Math.floor(audit.period/2),audit.period-1];
  const direct=starts.map(s=>checkWindow(s,width,limit,small));
  assert.equal(direct[2].lower,audit.minimum);
  for (const row of direct) assert.ok(row.lower>=audit.minimum && row.lower<=audit.maximum);
  for (const [w,ceiling,base] of [[1,13,[2,3]],[12,31,[2,3,5]],[37,47,[2,3,5,7]]]) {
    const report=alignedBound(w,ceiling,base);
    const all=Array.from({length:report.period},(_,s)=>checkWindow(s,w,ceiling,base).lower);
    assert.deepEqual([report.minimum,report.maximum,report.worstStart],
      [Math.min(...all),Math.max(...all),all.indexOf(Math.min(...all))]);
  }
  return {audit,direct};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyAlignedCertificate(),null,2));
}
