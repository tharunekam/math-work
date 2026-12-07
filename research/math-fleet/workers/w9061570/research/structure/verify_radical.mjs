function checkBudgets() {
  function isPrime(n) {
    if (n < 2) return false;
    for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
    return true;
  }
  const primes = Array.from({length: 260}, (_, i) => i + 2).filter(isPrime);
  const decimalWidth = n => 10n ** BigInt(String(n).length);
  let state = 7612419;
  function next(n) {
    state = (Math.imul(1664525, state) + 1013904223) >>> 0;
    return Math.floor((state / 4294967296) * n);
  }
  let eligible = 0, repeated = 0, maxDigits = 0;
  for (let trial = 0; trial < 40000; trial++) {
    const k = 1 + next(12), indexes = new Set();
    while (indexes.size < k) indexes.add(next(primes.length));
    let N = 1n, code = 0n, radical = 1n, powerful = 1n, W = 1n, S = 0, t = 0;
    for (const index of Array.from(indexes).sort((a, b) => a-b)) {
      const p = BigInt(primes[index]);
      const e = next(5) < 3 ? 1 : 2 + next(trial % 3 === 0 ? 40 : 5);
      const power = p ** BigInt(e), exponent = BigInt(e);
      N *= power;
      radical *= p;
      code = (code * decimalWidth(p) + p) * decimalWidth(e) + exponent;
      W *= decimalWidth(e) / 10n;
      S += e - 1;
      if (e > 1) { powerful *= power; t++; }
    }
    const E = N / radical;
    if (powerful > E * E || W ** 9n > 10n ** BigInt(S)) throw Error("factorization bound");
    let factorial = 1n;
    for (let j = 2; j <= t+1; j++) factorial *= BigInt(j);
    if (factorial > E) throw Error("distinct repeated primes");
    if (code <= 10n**BigInt(k)*radical*W) throw Error("leading width bound");
    if (N > code) continue;
    eligible++;
    if (t) repeated++;
    if (maxDigits < N.toString().length) maxDigits = N.toString().length;
    if (20n*E >= 3n*100n**BigInt(k)*W || S >= 7*k ||
        20n*E >= 3n*600n**BigInt(k)) throw Error("registered size condition");
  }
  return {factorizations:40000, encoding_at_least_input:eligible,
    with_repeated_primes:repeated, maximum_eligible_digits:maxDigits};
}

console.log(JSON.stringify(checkBudgets(),null,2));
