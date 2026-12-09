// Exact integer envelopes for four admissible octave-volume trajectories.
// No floating-point approximation is used in the square-root floor.
function isqrt(n) {
  if (n < 2n) return n;
  let x = n, y = (x + 1n) / 2n;
  while (y < x) { x = y; y = (x + n / x) / 2n; }
  return x;
}
const profiles = [];
for (const profile of ["lower", "upper", "alternating", "mixed"]) {
  const V = [0], D = [], L = [];
  for (let k = 0; k < 480; k++) {
    const extra = profile === "upper" || (profile === "alternating" && k % 2 === 1) ||
      (profile === "mixed" && (k * k + 13 * k + 7) % 19 < 9);
    V.push(V[k] + k + 1 + Number(extra));
  }
  for (const schedule of ["one-width", "constant-sixteen", "constant-two"]) {
    let nonempty = 0, admissible = 0, models = 0;
    let cumulative = 0n, peak = 0n, previous = 0n;
    for (let k = 0; k < V.length; k++) {
      const vol = BigInt(V[k]), rateFloor = Number(isqrt(2n * vol * vol) - vol);
      const width = (k+1).toString(2).length;
      L[k] = Math.max(0,rateFloor - (schedule === "one-width" ? width : schedule === "constant-sixteen" ? 16 : 2));
      D[k] = Math.max(0,rateFloor - (schedule === "one-width" ? 5*width+6 : schedule === "constant-sixteen" ? 96 : 13));
      if (k < 257) continue;
      let row = 0n;
      for (let s = 257; s <= k; s++) {
        models++;
        if (V[s] > L[k]+L[s] || V[k] > V[s]+L[k]) continue;
        admissible++;
        if (L[k] > 4*L[s-1]) throw new Error("prime height comparison");
        const exp = 2*(L[k]+L[s]) - V[k];
        if (exp > D[k]) throw new Error("overlap exponent");
        const budget = exp + 3 < 0 ? 0n : (1n << BigInt(exp+3)) / BigInt(L[s-1]);
        if (budget) nonempty++;
        row += budget;
      }
      cumulative += row;
      const terminal = 1n << BigInt(D[k]), w = BigInt(L[k]);
      if (15n*w*row > 512n*terminal || w*cumulative > 70n*terminal) throw new Error("terminal budget");
      if (16n*w*cumulative > 1n << BigInt(L[k])) throw new Error("prime supply");
      if (k > 257 && (D[k] - D[k-1] < 96 || L[k] > 2*L[k-1])) throw new Error("height growth");
      const scaled = (1000000n*w*cumulative) / terminal;
      if (scaled > peak) peak = scaled;
      previous = cumulative;
    }
    profiles.push({profile,schedule,heightPairs:models,admissible,nonempty,
      maxObservedRatioTimesMillion:peak.toString(),cumulativeBitLength:previous.toString(2).length});
  }
}
console.log(JSON.stringify(profiles));
