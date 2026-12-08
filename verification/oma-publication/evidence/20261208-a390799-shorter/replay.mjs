// Independent enumeration of the exact finite definition used by OEIS A390799 H1.

function isPrime(n) {
  if (n < 2) return false;
  for (let factor = 2; factor * factor <= n; factor += 1) {
    if (n % factor === 0) return false;
  }
  return true;
}

function hasAllDivisorSums(n) {
  const sums = new Set([0]);
  for (let divisor = 1; divisor <= n; divisor += 1) {
    if (n % divisor !== 0) continue;
    for (const total of [...sums]) sums.add(total + divisor);
  }
  for (let value = 1; value <= n; value += 1) {
    if (!sums.has(value)) return false;
  }
  return true;
}

function enumerate(n) {
  const roots = Array.from({ length: Math.floor(Math.sqrt(n)) + 1 }, (_, k) => k);
  const primeRoots = roots.filter(k => k === 0 || isPrime(2 * k + 1));
  const practicalRoots = roots.filter(k => k === 0 || hasAllDivisorSums(2 * k));
  const solutions = [];
  for (const x of primeRoots) {
    for (const y of primeRoots) {
      for (const u of practicalRoots.filter(k => k > 0)) {
        for (const v of practicalRoots) {
          if (x ** 4 + 2 * y ** 2 + u ** 2 + 3 * v ** 2 === n) solutions.push([x, y, u, v]);
        }
      }
    }
  }
  return { n, count: solutions.length, first: solutions[0] };
}

const rows = Array.from({ length: 40 }, (_, i) => enumerate(i + 1));
console.log(JSON.stringify(rows));
