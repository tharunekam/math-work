/** Independently recompute all failures up to the point where the full shift prefix is usable. */
export function finiteWindow(budget, parity, bound) {
  const fib = [1, 2];
  while (fib.at(-1) <= bound) fib.push(fib.at(-1) + fib.at(-2));
  const shifts = new Set();
  for (const a of fib) for (const b of fib) {
    const h = a + b*b;
    if ((a%2 || b%2) && h <= bound && h%2 !== parity) shifts.add(h);
  }
  const ordered = [...shifts].sort((a, b) => a-b);
  if (ordered.at(-1) !== bound) throw Error("bound must be the last eligible shift");
  const factors = Array.from({length: bound+3}, () => []);
  for (let prime = 2; prime <= bound+2; prime++) {
    if (factors[prime].length) continue;
    for (let multiple = prime; multiple <= bound+2; multiple += prime) {
      factors[multiple].push(prime);
    }
  }
  function cover(remaining, slots, chosen) {
    if (remaining.length === 0) return true;
    if (slots === 0) return false;
    let pivot = remaining[0];
    for (const value of remaining) {
      if (factors[value].length < factors[pivot].length) pivot = value;
    }
    for (const prime of factors[pivot]) {
      chosen.push(prime);
      if (cover(remaining.filter(value => value%prime !== 0), slots-1, chosen)) return true;
      chosen.pop();
    }
    return false;
  }
  const failures = [];
  let lastColors = [];
  for (let n = parity; n <= bound+2; n += 2) {
    const residuals = [], forced = new Set();
    for (const h of ordered) {
      if (h+3 > n) break;
      const residual = n-h;
      residuals.push(residual);
      if (factors[residual].length === 1) forced.add(factors[residual][0]);
      if (forced.size > budget) break;
    }
    if (forced.size > budget) continue;
    const remaining = residuals.filter(value => !factors[value].some(p => forced.has(p)));
    const chosen = [...forced];
    if (cover(remaining, budget-forced.size, chosen)) {
      if (chosen.length > budget || !residuals.every(v => chosen.some(p => v%p === 0))) {
        throw Error("invalid cover");
      }
      failures.push(n);
      lastColors = chosen;
    }
  }
  return {budget, parity, bound, points: ordered.length, failures, lastColors,
    lastFailure: failures.at(-1), firstUniform: failures.at(-1)+2};
}

if (typeof process !== "undefined" && import.meta.url === new URL(process.argv[1], "file:").href) {
  const args = process.argv.slice(2).map(Number);
  if (args.length !== 3 || !args.every(Number.isSafeInteger) ||
      args[0] < 0 || ![0,1].includes(args[1]) || args[2] < 2) {
    throw Error("usage: node verify-finite-window.mjs BUDGET INPUT_PARITY LAST_SHIFT");
  }
  console.log(JSON.stringify(finiteWindow(...args)));
}
