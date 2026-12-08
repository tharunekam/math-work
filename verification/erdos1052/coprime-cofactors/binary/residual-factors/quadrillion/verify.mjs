// Run "node verify.mjs" for the receipt, or append "--list" for every candidate.
const bound = 10n ** 15n;
const firstTwelvePrimes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
const firstTwelveCounterexample = 318665857834031151167461n;
if (bound >= firstTwelveCounterexample) throw Error("Primality proof range exceeded");

function modPow(base, exponent, modulus) {
  let result = 1n;
  while (exponent > 0n) {
    if (exponent & 1n) result = result * base % modulus;
    base = base * base % modulus;
    exponent >>= 1n;
  }
  return result;
}

function isPrime(q) {
  if (q < 2) return false;
  for (const prime of firstTwelvePrimes) {
    if (q === prime) return true;
    if (q % prime === 0) return false;
  }
  const n = BigInt(q);
  let oddPart = n - 1n;
  let powerOfTwo = 0;
  while (oddPart % 2n === 0n) {
    oddPart /= 2n;
    ++powerOfTwo;
  }
  return firstTwelvePrimes.every(base => {
    let residue = modPow(BigInt(base), oddPart, n);
    if (residue === 1n || residue === n - 1n) return true;
    for (let j = 1; j < powerOfTwo; ++j) {
      residue = residue * residue % n;
      if (residue === n - 1n) return true;
    }
    return false;
  });
}

function generateCandidates() {
  // The queue and closure rules follow ../admissible.mjs. Product bounds here
  // use BigInt, and primality is deterministic through the new cutoff.
  const children = new Map([[7, []], [13, [7]]]);
  const queue = [13];
  const processed = [];
  const maxOdd = (bound + 1n) / 2n;
  let products = 0;
  let primalityTests = 0;

  function compatible(q, directChildren) {
    const supplier = new Map([[3, 5], [5, 2], [7, 13]]);
    const visited = new Set();
    const pending = [q];
    let numerator = 1n;
    let denominator = 1n;
    while (pending.length > 0) {
      const v = pending.pop();
      if (visited.has(v)) continue;
      visited.add(v);
      if (v !== 7 && v !== 13) {
        numerator *= BigInt(v + 1);
        denominator *= BigInt(v);
        if (64n * numerator >= 65n * denominator) return false;
      }
      for (const r of (v === q ? directChildren : children.get(v))) {
        if (supplier.has(r) && supplier.get(r) !== v) return false;
        supplier.set(r, v);
        pending.push(r);
      }
    }
    return true;
  }

  function emit(odd, selected) {
    ++products;
    for (let product = odd; product <= maxOdd; product *= 53n) {
      for (let weight = 2n * product; weight <= bound + 1n; weight *= 2n) {
        // Every q is at most 10^15 and is represented exactly as a Number.
        const q = Number(weight - 1n);
        if (q <= 64 || q % 3 !== 1 || q % 5 === 4 || q % 7 === 6) continue;
        ++primalityTests;
        if (!isPrime(q) || !compatible(q, selected)) continue;
        if (children.has(q)) throw Error("Repeated prime factorization");
        children.set(q, [...selected]);
        queue.push(q);
      }
    }
  }

  function subsets(odd, first, selected) {
    emit(odd, selected);
    const cap = Number(maxOdd / odd);
    for (let i = first; i < processed.length && processed[i] <= cap; ++i) {
      selected.push(processed[i]);
      subsets(odd * BigInt(processed[i]), i + 1, selected);
      selected.pop();
    }
  }

  emit(1n, []);
  for (let i = 0; i < queue.length; ++i) {
    const q = queue[i];
    if (BigInt(q) <= maxOdd) subsets(BigInt(q), 0, [q]);
    // At the next iteration any subset can use q and earlier processed entries.
    processed.push(q);
    processed.sort((a, b) => a - b);
  }
  const candidates = [...children.keys()].filter(q => q !== 7).sort((a, b) => a - b);
  return {candidates, products, primalityTests};
}

const {candidates, products, primalityTests} = generateCandidates();
const checks = [];
for (const p of [2657, 3761]) {
  if (!isPrime(p)) throw Error("The index must be prime");
  const modulus = 4 * p;
  const binary = 4n ** BigInt(p) + 1n;
  const filtered = candidates.filter(q => (q - 1) % modulus === 0);
  const rows = filtered.map(q => {
    const remainder = Number(binary % BigInt(q));
    if (remainder === 0) throw Error("Original binary component has a candidate factor");
    return {q, remainder};
  });
  checks.push({p, modulus, rows});
}
const receipt = {
  bound: Number(bound),
  miller_rabin_prime_bases: firstTwelvePrimes,
  least_composite_passing_all_bases: firstTwelveCounterexample.toString(),
  candidate_count_including_13: candidates.length,
  ordinary_candidate_count: candidates.length - 1,
  candidate_sum_including_13: candidates.reduce((sum, q) => sum + BigInt(q), 0n).toString(),
  squarefree_products: products,
  primality_tests: primalityTests,
  checks,
};
if (typeof process !== "undefined" && process.argv.includes("--list")) {
  console.log(candidates.join("\n"));
} else {
  console.log(JSON.stringify(receipt, null, 2));
}
