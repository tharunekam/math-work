// Exact finite-rank primorial word counts and small-phase bounds.
// Run using Node.js: node finite-word-sandwich.mjs
const primes = [2, 3, 5, 7, 11, 13, 17];

function gcd(a, b) {
  while (b !== 0) [a, b] = [b, a % b];
  return a;
}

function choose(n, k) {
  if (k > n) return 0n;
  let result = 1n;
  for (let i = 1; i <= k; i++) {
    result = result * BigInt(n - k + i) / BigInt(i);
  }
  return result;
}

function anchoredFamily(sortedSites, anchor, size, onSubset, buffer = [], lo = 0) {
  if (buffer.length === size) {
    onSubset(buffer.map((value) => value - anchor).join(","));
    return;
  }
  for (let i = lo; i <= sortedSites.length - size + buffer.length; i++) {
    buffer.push(sortedSites[i]);
    anchoredFamily(sortedSites, anchor, size, onSubset, buffer, i+1);
    buffer.pop();
  }
}

const rows = [];
for (const cutoff of [5, 7, 11, 13, 17]) {
  const P = primes.filter((p) => p <= cutoff).reduce((a, p) => a*p, 1);
  const units = [];
  for (let n = 1; n < P; n++) if (gcd(n, P) === 1) units.push(n);
  for (let k = 1; k <= Math.min(8, units.length-1); k++) {
    const words = new Set();
    const gapStrings = new Set();
    let maxSpan = 0;
    for (let i = 0; i+k < units.length; i++) {
      const offsets = [], gaps = [];
      for (let j = 1; j <= k; j++) {
        offsets.push(units[i+j]-units[i]);
        gaps.push(units[i+j]-units[i+j-1]);
      }
      words.add(offsets.join(","));
      gapStrings.add(gaps.join(","));
      maxSpan = Math.max(maxSpan, offsets[k-1]);
    }
    if (words.size !== gapStrings.size) throw Error("offset and gap counts differ");
    const Q = primes.filter((p) => p<=k && p<=cutoff).reduce((a,p)=>a*p,1);
    let upper = 0n;
    for (let r=0; r<Q; r++) {
      if (gcd(r,Q)!==1) continue;
      let capacity=0;
      for (let d=1;d<=maxSpan;d++) if(gcd(r+d,Q)===1) capacity++;
      upper += choose(capacity,k);
    }
    if (BigInt(words.size)>upper) throw Error("phase count upper bound");
    // Extend a realized seed while every k-subset is still present in the word set.
    const eligible=Array.from(words.values().next().value.split(","), Number);
    let verifiedSubsets=1;
    for (let d=2; d<=Math.min(64,maxSpan); d+=2) {
      if (eligible.includes(d)) continue;
      const candidate=[...eligible,d].sort((a,b)=>a-b);
      let pass=true, count=0;
      anchoredFamily(candidate,0,k,(key)=>{ if(!words.has(key)) pass=false; count++; });
      if (!pass) continue;
      eligible.push(d);
      eligible.sort((a,b)=>a-b);
      verifiedSubsets=count;
    }
    if (choose(eligible.length,k)!==BigInt(verifiedSubsets)) throw Error("anchor count");
    rows.push({cutoff,P,k,unit_count:units.length,max_span:maxSpan,word_count:words.size,
      small_primorial:Q,phase_upper:upper.toString(),anchored_offsets:eligible,
      anchored_subsets:verifiedSubsets});
  }
}
console.log(JSON.stringify({method:"exact integer arithmetic; nonwrapping primorial units; distinct gap and offset histograms compared",rows},null,2));
