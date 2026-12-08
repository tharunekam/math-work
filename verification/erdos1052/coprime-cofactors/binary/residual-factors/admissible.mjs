export function admissibleChildren(bound) {
  if (!Number.isSafeInteger(bound) || bound < 65 || bound > 1e12) {
    throw new RangeError("Use an integer from 65 through 10^12");
  }
  const limit = Math.floor(Math.sqrt(bound));
  const composite = new Uint8Array(limit + 1);
  const trialPrimes = [];
  for (let p = 2; p <= limit; p++) {
    if (composite[p]) continue;
    trialPrimes.push(p);
    for (let k = p * p; k <= limit; k += p) composite[k] = 1;
  }
  function isPrime(q) {
    for (const p of trialPrimes) {
      if (p * p > q) break;
      if (q % p === 0) return false;
    }
    return true;
  }

  const children = new Map([[7, []], [13, [7]]]);
  const queue = [13], processed = [];
  const limitOdd = Math.floor((bound + 1) / 2);
  let products = 0, primalityTests = 0;

  function compatible(q, direct) {
    const donor = new Map([[3, 5], [5, 2], [7, 13]]);
    const visited = new Set(), pending = [q];
    let numerator = 1n, denominator = 1n;
    while (pending.length) {
      const v = pending.pop();
      if (visited.has(v)) continue;
      visited.add(v);
      if (v !== 7 && v !== 13) {
        numerator *= BigInt(v + 1);
        denominator *= BigInt(v);
        if (64n * numerator >= 65n * denominator) return false;
      }
      for (const r of v === q ? direct : children.get(v)) {
        if (donor.has(r) && donor.get(r) !== v) return false;
        donor.set(r, v);
        pending.push(r);
      }
    }
    return true;
  }

  function emit(odd, selected) {
    products++;
    for (let product = odd; product <= limitOdd; product *= 53) {
      for (let even = 2 * product; even <= bound + 1; even *= 2) {
        const q = even - 1;
        if (q <= 64 || q % 3 !== 1 || q % 5 === 4 || q % 7 === 6) continue;
        primalityTests++;
        if (!isPrime(q) || !compatible(q, selected)) continue;
        if (children.has(q)) throw Error("Unexpected repeated factorization");
        children.set(q, [...selected]);
        queue.push(q);
      }
    }
  }

  function subsets(odd, start, selected) {
    emit(odd, selected);
    for (let i = start; i < processed.length; i++) {
      const p = processed[i];
      if (p > Math.floor(limitOdd / odd)) break;
      selected.push(p);
      subsets(odd * p, i + 1, selected);
      selected.pop();
    }
  }
  emit(1, []);
  for (let i = 0; i < queue.length; i++) {
    const q = queue[i];
    if (q <= limitOdd) subsets(q, 0, [q]);
    processed.push(q);
    processed.sort((a, b) => a - b);
  }
  const primes = [...children.keys()].filter(p => p !== 7).sort((a, b) => a-b);
  return {primes, children, products, primalityTests};
}
