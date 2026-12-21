// Enumerate all subcollection-product residue sets which still lack an opposite pair.
// A surviving state stands for every order of factors reaching it; states are never sampled.
export function census(prime) {
  const m = (prime - 1) / 2;
  const powers = [];
  for (let q = 1; q < prime; q++) {
    let v = 1;
    for (let k = 1; k < prime; k++) {
      v = v * q % prime;
      if (v === prime - 1) { powers.push([q,k]); break; }
      if (v === 1) break;
    }
  }
  const masks = [new Set([2n])], counts = [1], minCards = [1];
  for (let i = 1; i <= m; i++) {
    const next = new Set();
    for (const s of masks[i-1]) for (const [q] of powers) {
      let t = s;
      for (let r=1; r<prime; r++) if (s >> BigInt(r) & 1n) t |= 1n << BigInt(q*r % prime);
      let opp = false;
      for (let r=1; r<=m; r++) if ((t >> BigInt(r) & 1n) && (t >> BigInt(prime-r) & 1n)) { opp = true; break; }
      if (!opp) next.add(t);
    }
    masks.push(next); counts.push(next.size);
    minCards.push(next.size ? Math.min(...[...next].map(x=>x.toString(2).replaceAll("0","").length)) : null);
  }
  if (counts[m] || !counts[m-1]) throw Error("sharp threshold failed");
  return {prime, offset_factors_with_a_power_equal_minus_one:powers, opposing_pair_forced_at_length:m, surviving_distinct_states_by_length:counts, minimum_cardinality_by_length:minCards};
}
export function main() {return [19,29].map(census);}
