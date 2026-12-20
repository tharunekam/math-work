"use strict";

// Each refinement records a positive front-column index t. If the final
// half-size plus its prescribed offset is at least t, the registered
// predecessor lemma at spatial column 2t-1 excludes first-wrap agreement.
function refine(exponent, start, offsets) {
  let bits = BigInt(exponent);
  let period = 1n << bits;
  let phase = start % period;
  const tests = [];
  for (const offset of offsets) {
    const t = period - (phase + offset) % period;
    const frontExponent = 2n * t - 1n;
    const need = 1n << frontExponent;
    const next = need > period ? need : period;
    const liftCount = next / period;
    const lowQuotient = (phase + offset + t) / period;
    const lift = (liftCount - lowQuotient % liftCount) % liftCount;
    phase += lift * period;
    period = next;
    bits = frontExponent > bits ? frontExponent : bits;
    tests.push({offset, t, need});
  }
  if (phase % (1n << BigInt(exponent)) !== start % (1n << BigInt(exponent))) {
    throw new Error("Lost the starting congruence.");
  }
  for (const {offset,t,need} of tests) {
    if ((phase + offset + t) % need !== 0n) throw new Error("Invalid predecessor phase.");
  }
  return {bits, period, phase, tests};
}

// Solve a+j*odd = target modulo 2^bits by lifting one input bit at a time.
function oddIndex(a, odd, target, bits) {
  let j = 0n;
  let step = 1n;
  for (let i = 0n; i < bits; i++) {
    if (((a + j * odd - target) & step) !== 0n) j += step;
    step *= 2n;
  }
  if ((a+j*odd-target)%step !== 0n || j>=step) throw new Error("Odd-step refinement failed.");
  return j;
}

function agreesDirectly(halfSize) {
  return agreesAtCircumference(2*halfSize);
}

function agreesAtCircumference(n) {
  const nBig = BigInt(n);
  const ringMask = (1n << nBig)-1n;
  const lineMask = (1n << (2n*nBig+1n))-1n;
  let ring = 1n;
  let line = 1n << nBig;
  for (let i=0;i<n;i++) {
    const left = ((ring << 1n) & ringMask) | (ring >> (nBig-1n));
    const right = (ring >> 1n) | ((ring & 1n) << (nBig-1n));
    ring = left ^ (ring | right);
    line = ((line << 1n) ^ (line | (line >> 1n))) & lineMask;
  }
  return ((line >> nBig)&1n) === (ring&1n);
}

function run() {
  let oneResidue = 0;
  let indexChecks = 0;
  for (let r=0;r<=8;r++) {
    const K=1n<<BigInt(r);
    for (let a=0n;a<K;a++) {
      const cert = refine(r,a,[0n]);
      const bound = 2n*K-1n;
      if (cert.bits>bound) throw new Error("Exceeded the uniform exponent.");
      for (const odd of [1n,3n,13n,203n,65537n]) {
        const target=(cert.phase-a)/K;
        const j=oddIndex(0n,odd,target,cert.bits-BigInt(r));
        if ((a+j*K*odd-cert.phase)%cert.period!==0n) throw new Error("Residue missed.");
        indexChecks++;
      }
      oneResidue++;
    }
  }
  const patterns=[[0,0n,[0n,1n,3n,9n]],[1,1n,[31n,1048577n,3n]],
    [2,1n,[1234567891011n,97n]],[3,3n,[1048577n,131n]]];
  for (const [r,a,offsets] of patterns) refine(r,a,offsets);
  const actual=[];
  let physicalTests=0;
  for (let half=1;half<=512;half++) {
    const agrees = agreesDirectly(half);
    if (agrees) actual.push(half);
    for (let t=1;t<=Math.min(half,8);t++) {
      if ((BigInt(half+t) % (1n<<BigInt(2*t-1)))!==0n) continue;
      if (agrees) throw new Error("Direct line and ring contradict forced disagreement.");
      physicalTests++;
    }
  }
  if (actual.length!==1 || actual[0]!==4) throw new Error("Unexpected physical record.");
  return {oneResidue,indexChecks,multipleOffsetExamples:patterns.length,
    directHalfSizes:512,actualAgreements:actual,physicalTests};
}
if (typeof module !== "undefined") {
  module.exports={refine,oddIndex,agreesDirectly,agreesAtCircumference,run};
  if (require.main===module) console.log(JSON.stringify(run(),null,2));
}
