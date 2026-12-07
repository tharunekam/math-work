function verifySieveNineteen() {
  function gcd(a, b) {
    while (b !== 0n) [a, b] = [b, a % b];
    return a < 0n ? -a : a;
  }
  function fraction(numerator, denominator = 1n) {
    if (denominator <= 0n) throw Error("positive denominator required");
    const divisor = gcd(numerator, denominator);
    return {numerator: numerator / divisor, denominator: denominator / divisor};
  }
  function add(a, b) {
    return fraction(a.numerator * b.denominator + b.numerator * a.denominator,
      a.denominator * b.denominator);
  }
  function multiply(a, b) {
    return fraction(a.numerator * b.numerator, a.denominator * b.denominator);
  }
  function divide(a, b) {
    if (b.numerator <= 0n) throw Error("positive divisor required");
    return fraction(a.numerator * b.denominator, a.denominator * b.numerator);
  }
  function lessEqual(a, b) {
    return a.numerator * b.denominator <= b.numerator * a.denominator;
  }
  function output(a) {
    return {numerator: a.numerator.toString(), denominator: a.denominator.toString()};
  }
  function require(condition, message) {
    if (!condition) throw Error(message);
  }
  function prime(n) {
    if (n < 2n) return false;
    for (let divisor = 2n; divisor * divisor <= n; divisor++)
      if (n % divisor === 0n) return false;
    return true;
  }
  function logTwo(n) {
    let exponent = 0n;
    while (n > 1n) {
      n /= 2n;
      exponent++;
    }
    return exponent;
  }
  let shellBudget = fraction(0n);
  for (let index = 8n; index < 16n; index++)
    shellBudget = add(shellBudget, fraction(2n, index));
  require(lessEqual(shellBudget, fraction(3n, 2n)), "eight-shell rational budget");
  const smallBlocks = [];
  for (const exponent of [1n, 2n, 4n]) {
    let mass = fraction(0n), density = fraction(1n);
    const primes = [];
    for (let p = 2n ** exponent + 1n; p <= 2n ** (2n * exponent); p++) {
      if (!prime(p)) continue;
      primes.push(p.toString());
      mass = add(mass, fraction(1n, p));
      density = multiply(density, fraction(p - 1n, p));
    }
    require(lessEqual(mass, fraction(3n, 2n)), "small-block mass");
    require(lessEqual(fraction(1n, 7n), density), "small-block density");
    smallBlocks.push({exponent: exponent.toString(), primes, mass: output(mass),
      density: output(density)});
  }
  require(11n ** 15n <= 7n ** 8n * 4n ** 15n, "exponential upper-bound arithmetic");
  const first = fraction(7n * 3n ** 5n, 2n ** 5n * 120n);
  require(first.numerator === 567n && first.denominator === 1280n, "initial factorial error");
  const total = divide(multiply(fraction(2n), first), fraction(53n, 56n));
  require(total.numerator === 3969n && total.denominator === 4240n, "paired error sum");
  require(lessEqual(total, fraction(15n, 16n)), "surviving one-sixteenth density");
  let factorial = 120n;
  for (let k = 0n; k <= 128n; k++) {
    require(120n * 42n ** k <= factorial, "factorial comparison");
    factorial *= (6n + 2n * k) * (7n + 2n * k);
  }
  for (let m = 0n; m <= 128n; m++) {
    let weighted = 0n;
    for (let j = 0n; j < m; j++)
      weighted += (5n + j) * 2n ** (m - j);
    require(weighted + 2n * (m + 6n) === 12n * 2n ** m, "weighted finite identity");
    if (m >= 2n) {
      let tail = 0n;
      for (let j = 2n; j < m; j++)
        tail += (5n + 2n * (j / 2n)) * 2n ** (m - j);
      require(tail <= 4n * 2n ** m, "two-capped-block modulus");
    }
  }
  for (let x = 2n; x <= 4096n; x++) {
    const m = logTwo(logTwo(x) + 1n) + 1n;
    const scale = 2n ** (2n ** m);
    const middle = 2n ** (2n ** (m - 1n));
    require(m >= 2n && middle <= 2n * x, "middle scale");
    require(scale <= (2n * x) ** 2n, "outer scale");
    const capped = 16n * x * (2n * x ** 5n * (2n * x) ** 5n * ((2n * x) ** 2n) ** 4n);
    require(capped === 2n ** 18n * x ** 19n, "final polynomial identity");
  }
  return {
    status: "EXACT_ARITHMETIC_REPLAY_LEAN_PENDING",
    mass_budget: output(shellBudget),
    small_blocks: smallBlocks,
    exp_comparison: {
      numerator: (11n ** 15n).toString(),
      upper_after_clearing_denominators: (7n ** 8n * 4n ** 15n).toString()
    },
    first_error: output(first),
    paired_total_error: output(total),
    remaining_margin_before_fifteen_sixteenths: output(fraction(3n, 2120n)),
    factorial_checks: 129,
    weighted_identity_checks: 129,
    cutoff_checks: 4095,
    proposed_bound: "For every x >= 2, Erdos687.Y x <= 2^18 * x^19.",
    dependency: "Existing dyadic shell mass, positive Bonferroni envelopes, factorial moments and accumulated canonical CRT error bound.",
    formal_status: "The new uniform three-halves shell bound, one-seventh block density, paired order budget and two-capped modulus lemmas still require Lean proofs."
  };
}

const result = verifySieveNineteen();
if (typeof process !== "undefined" && process.stdout) process.stdout.write(JSON.stringify(result, null, 2) + "\n");
