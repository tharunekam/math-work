/* Exhaust all subsets of {0,...,10} and all integer shifts from -31 to 31.
   Compute six-energy from positive-three-sum histograms, independently of the
   ordered signed triple histograms a+b-c used to test the autocorrelation. */
function replay() {
  const n = 11;
  let subsets = 0, cases = 0, b3Sets = 0;
  let correlationFailures = 0, overlapFailures = 0;
  let minSlackAtNonemptyOverlap = Infinity;
  for (let mask = 0; mask < (1 << n); ++mask) {
    const A = Array.from({length: n}, (_, i) => i).filter(i => ((mask >> i) & 1));
    const g = new Map(), t3 = new Map(), unorderedThreeSums = new Set();
    let b3 = true;
    for (const a of A) for (const b of A) for (const c of A) {
      const x = a+b-c, y = a+b+c;
      g.set(x, (g.get(x) || 0) + 1);
      t3.set(y, (t3.get(y) || 0) + 1);
      if (a <= b && b <= c) {
        if (unorderedThreeSums.has(y)) b3 = false;
        unorderedThreeSums.add(y);
      }
    }
    for (let t = -31; t <= 31; ++t) {
      let e6 = 0, corr = 0, overlap = 0;
      for (const [y, r] of t3) e6 += r * (t3.get(y-t) || 0);
      for (const [x, r] of g) {
        const s = g.get(x-t) || 0;
        corr += r*s;
        if (s > 0) ++overlap;
      }
      if (corr !== e6) ++correlationFailures;
      const slack = e6 + 4*A.length**2 - 4*overlap;
      if (slack < 0) ++overlapFailures;
      if (overlap) minSlackAtNonemptyOverlap = Math.min(minSlackAtNonemptyOverlap, slack);
      ++cases;
    }
    ++subsets;
    if (b3) ++b3Sets;
  }
  if (correlationFailures || overlapFailures) throw new Error("finite replay failed");
  return {subsets, cases, b3Sets, correlationFailures, overlapFailures, minSlackAtNonemptyOverlap};
}

console.log(JSON.stringify(replay()));
