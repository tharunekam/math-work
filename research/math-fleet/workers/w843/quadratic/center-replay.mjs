function centerConverseAudit() {
  function gcd(a, b) { while (b) { const rest = a % b; a = b; b = rest; } return a; }
  function check(half) {
    const modulus = 2 * half;
    let count = 0, added = 0, subtracted = 0;
    for (let n = 1; n <= modulus; n += 2) {
      if (gcd(n, modulus) !== 1) continue;
      const center = n <= half ? n + half : n - half;
      const common = gcd(modulus, center);
      if (common !== 2 || center > modulus || center < 0) throw Error("invalid center");
      const step = modulus / common;
      if (center + step === n) added++;
      else if (Math.max(0, center - step) === n) subtracted++;
      else throw Error("the unit is absent from its two center steps");
      count++;
    }
    return {modulus, unit_count:count, plus_step:added, minus_step:subtracted};
  }
  let moduli = 0, units = 0;
  for (let h = 1; h <= 999; h += 2) { const result = check(h); moduli++; units += result.unit_count; }
  let half = 1;
  const primorials = [{cutoff:2, ...check(half)}];
  for (const p of [3,5,7,11,13,17,19]) { half *= p; primorials.push({cutoff:p, ...check(half)}); }
  return {odd_halves_through_999:moduli, small_modulus_units:units, primorials};
}

console.log(JSON.stringify(centerConverseAudit(), null, 2));
