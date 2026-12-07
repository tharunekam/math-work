"use strict";
function check(condition, message) {
  if (!condition) throw Error(message);
}
function choose(n, k) {
  let value = 1n;
  for (let j = 1; j <= k; j++) value = value * BigInt(n + 1 - j) / BigInt(j);
  return value;
}
function sumPowers(n, degree) {
  const sums = [n];
  for (let k = 1; k <= degree; k++) {
    let value = n ** BigInt(k + 1);
    for (let j = 0; j < k; j++) value -= choose(k + 1, j) * sums[j];
    check(value % BigInt(k + 1) === 0n, "power sum division");
    sums[k] = value / BigInt(k + 1);
  }
  return sums[degree];
}
function histogram(weights) {
  let coefficients = [1n];
  for (let j = 0; j < 8; j++) {
    const next = Array(coefficients.length + weights.length - 1).fill(0n);
    coefficients.forEach((a, i) => weights.forEach((b, t) => { next[i+t] += a*b; }));
    coefficients = next;
  }
  return coefficients;
}
const prime = (1n << 1279n) - 1n;
const etaDen = 1n << 112n;
function instance(weights, Q, distinctMarks) {
  const D = weights.reduce((a,b) => a+b, 0n);
  const q16 = Q**16n, d16 = D**16n;
  const component = q16 + 2n * sumPowers(Q, 16);
  const weightMoment = weights.reduce((a,w) => a+w**16n, 0n);
  const denominator = q16*d16;
  const total = denominator + weightMoment * (component-q16);
  const diagonal = weightMoment*component;
  const allMixed = (d16-weightMoment)*q16;
  check(total === diagonal+allMixed, "signed 16-sum decomposition");
  // Bases eagerly fit without modular wrap and distinct nonzero bands
  // cannot coincide in the integers by their base valuations.
  const base = 2n*Q+1n;
  check(2n*Q*base**BigInt(weights.length-1) < prime, "field aliasing");
  const histogram8 = distinctMarks ? histogram(weights) : [D**8n];
  const matchedPairs = histogram8.reduce((a,x) => a+x*x,0n);
  const bad = (d16-matchedPairs)*q16;
  check(bad*etaDen <= total, "original near-eight law");
  const alphaDen = Q; // pi is a convex combination of Fejer kernels bounded by Q
  const light = weights.filter(w => 16n*w*alphaDen < D)
    .reduce((a,w) => a+w**16n*component,0n);
  check(8n*light <= denominator, "light components");
  const max = weights.reduce((a,w) => a>w?a:w,0n);
  let branch;
  if (total >= 2n*denominator) {
    branch = "concentrated sixteen-sum";
    check(4n*(diagonal-light) > total, "heavy diagonal collision mass");
  } else if (16n*max >= D) {
    branch = "heavy mixing component";
    check(etaDen*max**16n*component >= (1n << 43n)*total,
      "relative error on the heavy child");
  } else {
    branch = "seven-sum mixing";
    const unmixed7 = weights.reduce((a,w) => a+w**7n,0n);
    check((1n << 24n)*unmixed7 <= D**7n, "seven-sum total variation");
  }
  return {branches:branch, components:weights.length, Q:Q.toString(),
    physicalCollisionBits:total.toString(2).length-denominator.toString(2).length,
    distinctMarks, badPositive:bad>0n};
}
const cases = [
  instance(Array(32).fill(1n), 7n, false),
  instance([3n,2n,1n], 9n, false),
  instance([1n,1n], 1n<<230n, true),
  instance([1n,1n,1n,1n], 1n<<185n, true)
];
let supplementary = 0;
for (let T=2;T<=35;T++) {
  for (let j=2;j<9;j++) { instance(Array(T).fill(1n),BigInt(j),false); supplementary++; }
}
let affineChecks=0;
for (const p of [17,31,67,101]) {
  for (let unit=1;unit<p;unit++) {
    const field = x => (x%p+p)%p;
    let q=1;
    while (field(unit*q)!==1) q++;
    for (let r=0;r<Math.floor(p/4);r++) {
      const R=Math.floor(r/8), bins=Math.ceil(p/(R+1));
      check(bins*(R+1)>=p && 8*(R+1)>=r+1, "bin count");
      const slope=field(11*unit), c=field(7-q);
      for (let j=0;j<=R;j++) {
        check(field(slope*field(c+j*q)-slope*c)===field(11*j),"rank-one ordinary recovery");
        affineChecks++;
      }
    }
  }
}
const receipt={cases,supplementary,affineChecks,allChecksPassed:true};
if (typeof module !== "undefined") console.log(JSON.stringify(receipt,null,2));
