export default ({
  deadline: 0,
  certificates: {},
  factorCache: {},
  verified: new Set(["2"]),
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
  checkTime() {
    if (Date.now() >= this.deadline) throw Error("Computation checkpoint reached");
  },
  verify(prime) {
    const key = String(prime);
    if (this.verified.has(key)) return;
    const entry = this.certificates[key];
    if (!entry) throw Error("Missing Lucas certificate for " + key);
    const [base, factors] = entry, p = BigInt(prime), a = BigInt(base);
    let product = 1n;
    if (!(1n < a && a < p)) throw Error("Invalid Lucas base");
    for (const [q, exponent] of Object.entries(factors)) {
      if (!(2n <= BigInt(q) && BigInt(q) < p) || !Number.isInteger(exponent) || exponent <= 0) {
        throw Error("Invalid recursive Lucas factor");
      }
      product *= BigInt(q) ** BigInt(exponent);
      this.verify(BigInt(q));
    }
    if (product !== p - 1n || this.modPow(a, p - 1n, p) !== 1n) throw Error("Invalid Lucas product or power");
    for (const q of Object.keys(factors)) {
      if (this.gcd(this.modPow(a, (p - 1n) / BigInt(q), p) - 1n, p) !== 1n) {
        throw Error("Invalid Lucas order");
      }
    }
    this.verified.add(key);
  },
  probablePrime(n) {
    if (n < 2n) return false;
    const bases = [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n];
    for (const p of bases) {
      if (n === p) return true;
      if (n % p === 0n) return false;
    }
    let d = n - 1n, s = 0;
    while (d % 2n === 0n) {d >>= 1n; s++;}
    for (const a of bases) {
      let x = this.modPow(a, d, n);
      if (x === 1n || x === n - 1n) continue;
      let passed = false;
      for (let r = 1; r < s; r++) {
        x = x * x % n;
        if (x === n - 1n) {passed = true; break;}
      }
      if (!passed) return false;
    }
    return true;
  },
  divisor(n) {
    for (const p of [2n, 3n, 5n, 7n, 11n, 13n, 17n, 19n, 23n, 29n, 31n, 37n]) {
      if (n % p === 0n) return p;
    }
    for (let c = 1n; ; c++) {
      this.checkTime();
      let y = 2n, x = 0n, saved = 0n, g = 1n, product = 1n, radius = 1;
      const next = value => (value * value + c) % n;
      while (g === 1n) {
        x = y;
        for (let i = 0; i < radius; i++) {
          y = next(y);
          if (i % 1024 === 0) this.checkTime();
        }
        for (let start = 0; start < radius && g === 1n; start += 64) {
          saved = y;
          for (let i = 0; i < Math.min(64, radius - start); i++) {
            y = next(y);
            const difference = x >= y ? x - y : y - x;
            product = product * difference % n;
          }
          g = this.gcd(product, n);
          this.checkTime();
        }
        radius *= 2;
      }
      if (g === n) {
        do {
          saved = next(saved);
          g = this.gcd(x - saved, n);
          this.checkTime();
        } while (g === 1n);
      }
      if (g !== n) return g;
    }
  },
  factor(n) {
    this.checkTime();
    if (n === 1n) return [];
    if (this.factorCache[String(n)]) return this.factorCache[String(n)].map(BigInt);
    let factors;
    if (this.probablePrime(n)) factors = [n];
    else {
      const divisor = this.divisor(n);
      factors = [...this.factor(divisor), ...this.factor(n / divisor)];
    }
    this.factorCache[String(n)] = factors.map(String);
    return factors;
  },
  prove(prime) {
    const p = BigInt(prime), key = String(p);
    this.checkTime();
    if (this.certificates[key] || p === 2n) {this.verify(p); return;}
    const factors = {};
    for (const q of this.factor(p - 1n)) factors[String(q)] = (factors[String(q)] || 0) + 1;
    for (const q of Object.keys(factors)) this.prove(BigInt(q));
    for (let a = 2n; a < p; a++) {
      this.checkTime();
      if (this.modPow(a, p - 1n, p) !== 1n) continue;
      if (!Object.keys(factors).every(q =>
          this.gcd(this.modPow(a, (p - 1n) / BigInt(q), p) - 1n, p) === 1n)) continue;
      this.certificates[key] = [String(a), factors];
      this.verify(p);
      return;
    }
    throw Error("No full Lucas witness");
  }
});
