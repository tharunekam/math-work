import {check,gcd,lift,reducedGaps} from './wheel-census.mjs';

function componentStats(D, h) {
  const gaps = reducedGaps(D);
  const cut = gaps.findIndex(g => g > h);
  if (cut < 0) return null;
  let span = 0, population = 1, maxSpan = 0, maxPopulation = 1;
  for (let step = 1; step <= gaps.length; ++step) {
    const g = gaps[(cut + step) % gaps.length];
    if (g > h) {
      maxSpan = Math.max(maxSpan, span);
      maxPopulation = Math.max(maxPopulation, population);
      span = 0;
      population = 1;
    } else {
      span += g;
      ++population;
    }
  }
  const largestGap = gaps.reduce((m, g) => Math.max(m, g), 0);
  check(maxSpan <= D-largestGap, "normalized gap failed to bound every component");
  return {maxSpan, maxPopulation, largestGap};
}

function verifyQuotients(P, q, gaps) {
  const first = gaps.findIndex(g => g % q !== 0), n = gaps.length;
  const maximum = gaps.reduce((a,b) => Math.max(a,b), 0), h = Math.floor(maximum / q);
  let maxPopulation = 0, maxSpan = 0, blocks = 0, checkedSteps = 0;
  let endpoint = 1 + gaps.slice(0, first).reduce((a,b) => a + b, 0);
  let firstQuotient, previous, shift, population;
  for (let step = 0; step <= n; ++step) {
    const idx = (first + step) % n, g = gaps[idx];
    if (step > 0) {
      const t = (endpoint + shift) / q;
      check(Number.isInteger(t) && gcd(t, P) === 1, "invalid deleted quotient");
      if (population > 0) {
        check(0 < t - previous && t - previous <= h, "quotient step exceeds threshold");
        for (let k = previous + 1; k < t; ++k)
          check(gcd(k, P) !== 1, "scaled residues were not consecutive P-units");
        ++checkedSteps;
      } else firstQuotient = t;
      ++population;
      previous = t;
      if (g % q !== 0) {
        ++blocks;
        maxPopulation = Math.max(maxPopulation, population);
        maxSpan = Math.max(maxSpan, t - firstQuotient);
      }
    }
    if (g % q !== 0 && step < n) {
      shift = 0;
      while ((endpoint + g + shift) % q !== 0) shift += P;
      population = 0;
    }
    endpoint += g;
  }
  return {h, blocks, checkedSteps, maxPopulation, maxSpan};
}

function runBarrierCensus() {
  const primes = [2,3,5,7,11,13];
  let transitions = 0, deletedBlocks = 0, scaledSteps = 0, barrierDivisors = 0;
  let smallGapTransitions = 0, sharpTwoDeletions = 0, sharperThanPeriodMinusGap = 0;
  const selected = [];
  for (let mask = 0; mask < 1 << primes.length; ++mask) {
    const factors = primes.filter((_, i) => (mask & (1 << i)) !== 0);
    const P = factors.reduce((a,b) => a*b, 1);
    if (P > 5000) continue;
    const old = reducedGaps(P);
    for (const q of primes) {
      if (P % q === 0) continue;
      const liftResult = lift(P, q, old);
      const actual = verifyQuotients(P, q, old);
      ++transitions;
      deletedBlocks += actual.blocks;
      scaledSteps += actual.checkedSteps;
      check(actual.maxPopulation === liftResult.longestDeletedRun, "run-count mismatch");
      for (let dm = 0; dm < 1 << factors.length; ++dm) {
        const D = factors.reduce((a,b,i) => (dm & (1 << i)) ? a*b : a, 1);
        const bounds = componentStats(D, actual.h);
        if (bounds === null) continue;
        ++barrierDivisors;
        if (bounds.maxSpan < D - bounds.largestGap) ++sharperThanPeriodMinusGap;
        check(actual.maxSpan <= bounds.maxSpan &&
          actual.maxPopulation <= bounds.maxPopulation, "a quotient crossed a barrier");
        check(liftResult.newMaximum <= 2*liftResult.oldMaximum + q*bounds.maxSpan,
          "new gap exceeds component bound");
      }
      if (P % 6 === 0 && liftResult.oldMaximum < 4*q) {
        ++smallGapTransitions;
        check(actual.maxPopulation <= 2, "a run of three survived the modulo-3 test");
        if (actual.maxPopulation === 2) {
          ++sharpTwoDeletions;
          if (selected.length < 3) selected.push({P,q,oldMaximum:liftResult.oldMaximum,...actual});
        }
      }
    }
  }
  return {transitions,deletedBlocks,scaledSteps,barrierDivisors,sharperThanPeriodMinusGap,smallGapTransitions,
    sharpTwoDeletions,firstSharpCases:selected};
}

console.log(JSON.stringify(runBarrierCensus(), null, 2));
