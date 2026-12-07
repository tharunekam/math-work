export default ({
  gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
  },
  modPow(a, exponent, modulus) {
    let result = 1n;
    for (a %= modulus; exponent !== 0n; exponent >>= 1n, a = a * a % modulus) {
      if (exponent & 1n) result = result * a % modulus;
    }
    return result;
  },
  primeDivisors(n) {
    const factors = [];
    for (let p = 2; p * p <= n; p++) {
      if (n % p !== 0) continue;
      factors.push(p);
      while (n % p === 0) n /= p;
    }
    if (n > 1) factors.push(n);
    return factors;
  },
  divisors(factors) {
    let values = [1n];
    for (const [prime, exponent] of factors) {
      const next = [];
      let power = 1n;
      for (let e = 0; e <= exponent; e++, power *= prime) {
        for (const value of values) next.push(value * power);
      }
      values = next;
    }
    return values;
  },
  splitDivisors(factors) {
    const groups = [[], []], sizes = [1, 1];
    factors = [...factors].sort((a, b) => b[1] - a[1] || (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    for (const pair of factors) {
      const side = Number(sizes[1] < sizes[0]);
      groups[side].push(pair);
      sizes[side] *= pair[1] + 1;
    }
    return groups.map(group => this.divisors(group));
  },
  parseRelaxation(number, encoding) {
    const digits = String(encoding);
    const parse = (remaining, index, previous) => {
      if (remaining === 1n) return index === digits.length ? [] : null;
      if (index >= digits.length || digits[index] === "0") return null;
      if (remaining > previous && digits.slice(index) === String(remaining) + "1") {
        return [[String(remaining), 1]];
      }
      let prime = 0n;
      for (let end = index; end < digits.length - 1; end++) {
        prime = prime * 10n + BigInt(digits.charCodeAt(end) - 48);
        if (prime * prime > remaining) break;
        if (prime <= previous || (prime > 5n && !"1379".includes(digits[end])) ||
            remaining % prime !== 0n) continue;
        let quotient = remaining, exponent = 0;
        while (quotient % prime === 0n) {
          quotient /= prime;
          exponent++;
        }
        const exponentText = String(exponent);
        if (!digits.startsWith(exponentText, end + 1)) continue;
        const rest = parse(quotient, end + 1 + exponentText.length, prime);
        if (rest !== null) return [[String(prime), exponent], ...rest];
      }
      return null;
    };
    return parse(BigInt(number), 0, 1n);
  },
  scanDenominator(denominator, period) {
    const unitInverse = {1: 1n, 3: 7n, 7: 3n, 9: 9n}[String(denominator % 10n)];
    if (unitInverse === undefined) throw Error("Nonunit denominator");
    let encoding = (unitInverse * denominator - 1n) / 10n;
    let widths = 0;
    const matches = [];
    for (let length = 1; length <= period; length++) {
      const carry = ((-encoding * unitInverse) % 10n + 10n) % 10n;
      encoding = (encoding + carry * denominator) / 10n;
      if (carry !== 0n || denominator > 100n * encoding) continue;
      widths++;
      const factors = this.parseRelaxation(denominator + 10n, encoding);
      if (factors === null) continue;
      let represented = 1n, text = "";
      for (const [prime, exponent] of factors) {
        represented *= BigInt(prime) ** BigInt(exponent);
        text += prime + String(exponent);
      }
      if (represented !== denominator + 10n || text !== String(encoding) ||
          (10n * encoding * this.modPow(10n, BigInt(length), denominator) + 1n) % denominator !== 0n) {
        throw Error("Invalid relaxed factor decomposition");
      }
      matches.push([String(denominator + 10n), String(encoding), length, period, factors]);
    }
    return {widths, matches};
  },
  search(period, factorization, previous, budgetMilliseconds) {
    const factors = Object.entries(factorization).map(([p, e]) => [BigInt(p), e]);
    let product = 1n;
    for (const [p, e] of factors) product *= p ** BigInt(e);
    if (product !== 10n ** BigInt(period) - 1n) throw Error("Repunit product mismatch");
    const lower = this.primeDivisors(period).map(p => 10n ** BigInt(period / p) - 1n);
    const [left, right] = this.splitDivisors(factors);
    const result = previous || {period, completed_outer: 0, total_outer: left.length,
      exact_denominators: 0, width_candidates: 0, relaxed_encodings: []};
    if (result.period !== period || result.total_outer !== left.length) throw Error("Checkpoint mismatch");
    const endTime = Date.now() + budgetMilliseconds;
    for (let outer = result.completed_outer; outer < left.length; outer++) {
      for (const other of right) {
        const denominator = left[outer] * other;
        if (denominator < 100n || lower.some(x => x % denominator === 0n)) continue;
        result.exact_denominators++;
        const row = this.scanDenominator(denominator, period);
        result.width_candidates += row.widths;
        result.relaxed_encodings.push(...row.matches);
      }
      result.completed_outer = outer + 1;
      if (Date.now() >= endTime) break;
    }
    result.complete = result.completed_outer === left.length;
    return result;
  }
});
