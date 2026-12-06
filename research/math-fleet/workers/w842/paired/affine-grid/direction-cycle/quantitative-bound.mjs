import assert from "node:assert/strict";
import {pathToFileURL} from "node:url";

const triangle = n => n * (n - 1) / 2;

// For m outside the small and credited triangular families, provide the
// exact shift, local order bound, and start of the cofinite construction.
export function parameters(m) {
  assert.ok(Number.isSafeInteger(m) && m >= 3 && m <= 1000000000);
  const k = Math.ceil((1 + Math.sqrt(1 + 8*m)) / 2);
  assert.ok(triangle(k-1) < m && m <= triangle(k));
  if (m <= 809) return {m, prior: "explicit or symbolic lower range"};
  if (m <= triangle(k-1)+2) return {m, prior: "triangular plus one or two"};
  const h = (m-1) % 2 === triangle(k) % 2 ? 2 : 1;
  const S = k+1, r = Math.ceil(S/2), q0 = 16*S, base = 4*q0;
  const excluded = m-h;
  assert.ok(k >= 41 && q0 >= 492 && triangle(k-1) < excluded);
  assert.notEqual(triangle(k)%2,excluded%2);
  assert.ok(triangle(S)-2*(r-1) > excluded);
  assert.ok(triangle(base-1)+2 < 5000*m);
  return {m,k,h,S,r,q0,base,excluded,cofiniteLimit:triangle(base-1)+2};
}

export function verifyQuantitativeBound() {
  // e < 68/25. Sum through 5!, then bound the tail after 1/6! by a
  // geometric series with ratio 1/7.  e <= 163/60 + 7/4320.
  assert.ok((163n*72n+7n)*25n < 68n*4320n);
  // Squared base in the dense-tuple union bound at q=16 S.
  assert.ok(25n * 68n**3n < 512n * 25n**3n);
  // Pair expectation <1875/16. With dense expectation <1, some
  // outcome loses no more than 118, giving the required whole cells.
  assert.ok(1875/16 + 1 < 119);
  assert.equal(Math.floor(492/4)-118,5);
  // 5000*(T(k-1)+3) - (2048*(k+1)^2+2) has positive value and
  // positive, increasing first difference for every k>=41.
  const slack = k => 5000*(triangle(k-1)+3)-2048*(k+1)**2-2;
  assert.ok(slack(41)>0 && slack(42)>slack(41));
  assert.equal(slack(43)-2*slack(42)+slack(41),904);
  let direct=0, prior=0, largestRatio=0;
  for(let m=3;m<=100000;m++) {
    const res=parameters(m);
    if (res.prior) prior++;
    else { direct++; largestRatio=Math.max(largestRatio,res.cofiniteLimit/m); }
  }
  // The asymptotic statement follows from the symbolic bound in the proof.
  return {lastTargetTested:100000, direct, prior, largestRatio, examples:[811,892,893,10000,100000].map(parameters)};
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(verifyQuantitativeBound(),null,2));
