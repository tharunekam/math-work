function cumulativeRepresentations(endpoints) {
  const maximum = Math.max(...endpoints);
  const fib = [0, 1];
  while (fib.at(-1) <= maximum) fib.push(fib.at(-1) + fib.at(-2));
  const thresholds = new Set();
  const plans = endpoints.map(X => {
    const terms = [], rectangle = { pairs: 0, linear: 0, square: 0, corner: 0 };
    for (let s = 2; fib[s] <= X; s++) {
      for (let t = 2; fib[t] ** 2 <= X; t++) {
        const a = fib[s], b = fib[t] ** 2;
        if (a % 2 === 0 && fib[t] % 2 === 0) continue;
        const x = X - a - b;
        rectangle.pairs++;
        rectangle.linear += a;
        rectangle.square += b;
        rectangle.corner += Math.max(0, -x);
        if (x >= 3) {
          terms.push({ x, parity: (a + b + 1) % 2 });
          thresholds.add(x);
        }
      }
    }
    return { X, rectangle, terms };
  });
  const targets = [...thresholds].sort((a, b) => a - b);
  const primeCounts = new Map();
  const small = [];
  for (let p = 3; p * p <= maximum; p += 2) {
    if (small.every(q => p % q !== 0)) small.push(p);
  }
  let count = 0, i = 0;
  const halfWidth = 1 << 18;
  for (let a = 3; a <= maximum; a += 2 * halfWidth) {
    const b = Math.min(maximum, a + 2 * (halfWidth - 1));
    const size = Math.floor((b - a) / 2) + 1;
    const composite = new Uint8Array(size);
    for (const p of small) {
      if (p * p > b) break;
      let first = Math.max(p * p, Math.ceil(a / p) * p);
      if (first % 2 === 0) first += p;
      for (let j = (first - a) / 2; j < size; j += p) composite[j] = 1;
    }
    for (let j = 0; j < size; j++) {
      const x = a + 2 * j;
      while (i < targets.length && targets[i] < x) primeCounts.set(targets[i++], count);
      if (composite[j] === 0) count++;
    }
  }
  while (i < targets.length) primeCounts.set(targets[i++], count);
  return plans.map(({ X, rectangle, terms }) => {
    const sums = [0,0];
    for (const term of terms) sums[term.parity] += primeCounts.get(term.x);
    const actual = sums[0] + sums[1], L = Math.log(X);
    const phi = (1 + Math.sqrt(5)) / 2;
    const leading = 4 / (9 * Math.log(phi) ** 2) * X * L;
    const refined = X * rectangle.pairs / L - (rectangle.linear + rectangle.square) / L
                  + X * rectangle.pairs / L ** 2;
    if (![...sums, actual, ...Object.values(rectangle)].every(Number.isSafeInteger)) throw Error("unsafe integer");
    return { X, actual, evenInputs: sums[0], oddInputs: sums[1], rectangle,
             leadingRatio: actual / leading, refinedRatio: actual / refined,
             scaledRefinedRemainder: (actual - refined) * L / X };
  });
}

const data = cumulativeRepresentations([100,1000,10000,100000,1000000,10000000,40000000,100000000,250000000]);
console.log(JSON.stringify(data,null,2));
