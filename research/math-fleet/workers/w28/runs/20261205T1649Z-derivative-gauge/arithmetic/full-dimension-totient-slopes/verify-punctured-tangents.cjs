'use strict';

// The bounds below use integer arithmetic throughout.
function run() {
  let heightIdentities = 0;
  for (let shift = 1n; shift <= 32n; shift++) {
    let prefixSum = 0n;
    for (let stage = 0n; stage <= 160n; stage++) {
      const next = (stage + 1n + shift) * 4n ** (stage + 1n);
      const exact = 4n ** (stage + 2n) + 12n * shift - 4n;
      if (3n * (next - 3n * prefixSum) !== exact) throw Error('quartic height');
      prefixSum += next;
      heightIdentities++;
    }
  }

  let signedLocations = 0;
  for (const scale of [251n, 509n, 1021n, 2039n]) {
    const tailDen = scale ** 4n;
    for (let label = scale; label <= 2n * scale; label++) {
      for (const shift of [0n, 3n]) {
        const [lo, hi] = shift === 0n ? [49n, 102n] : [-252n, -198n];
        for (const perturbation of [-1n, 0n, 1n]) {
          for (const tailLoss of [0n, 1n, 2n]) {
            const den = scale ** 2n * label * tailDen;
            const scaledValue = (scale ** 2n + shift * scale + perturbation)
                * (label - 1n) * (tailDen - tailLoss);
            const displacement = scale * (den - scaledValue);
            if (100n * displacement < lo * den || 100n * displacement > hi * den) {
              throw Error('signed prefix location');
            }
            signedLocations++;
          }
        }
      }
    }
  }

  let reciprocalProfileIdentities = 0;
  for (let logScale = 16n; logScale <= 160n; logScale++) {
    for (let left = -8n; left <= 8n; left++) {
      for (let right = -8n; right < left; right++) {
        const coefficient = left - right;
        const denominator = (logScale - left) * (logScale - right);
        const difference = logScale ** 2n * (logScale - right)
                         - logScale ** 2n * (logScale - left);
        const remainder = coefficient * ((left + right) * logScale - left * right);
        if (difference - coefficient * denominator !== remainder) throw Error('reciprocal profile');
        reciprocalProfileIdentities++;
      }
    }
  }
  return {heightIdentities, signedLocations, reciprocalProfileIdentities};
}

console.log(JSON.stringify(run(), null, 2));
