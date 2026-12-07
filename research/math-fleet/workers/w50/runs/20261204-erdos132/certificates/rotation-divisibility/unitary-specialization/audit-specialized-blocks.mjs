// Specialize the complete reciprocal matrix at each allowable prime, split into finite blocks, and check all coordinate differences and ordered triangle identities.
const audit = function() {
  function gcd(a, b) {
    while (b) {
      [a, b] = [b, a % b]
    }
    return Math.abs(a)
  }

  function primes(n) {
    const t = [];
    for (let i = 2; i * i <= n; i++)
      if (n % i === 0) {
        t.push(i);
        while (n % i === 0) n /= i
      }
      if (n > 1) t.push(n);
    return t
  }

  function inverseMod(x, p) {
    for (let i = 1; i < p; i++)
      if ((i * x) % p === 1) return i;
    throw Error('not invertible')
  }
  let seed = 521561054;

  function nextRandom() {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed
  }
  const candidates = [];
  for (let d = 2; d <= 50; d++)
    for (let n = 1; n < d; n++)
      if (gcd(n, d) === 1) candidates.push([n, d]);
  let split = 0,
    charts = 0,
    triples = 0;
  let total = 0,
    pairs = 0,
    trials = 0,
    pressure = 0,
    zeros = 0,
    tight = 0;
  let example = null;
  for (let s = 0; s < 6000; s++) {
    const n = 5 + nextRandom() % 7;
    const sites = [
        [0, 1],
        [1, 1]
      ],
      used = new Set();
    while (sites.length < n) {
      const p = nextRandom() % candidates.length;
      if (!used.has(p)) {
        sites.push(candidates[p]);
        used.add(p)
      }
    }
    const denominatorPrimes = new Set();
    for (let i = 0; i < n; i++)
      for (let j = i + 1; j < n; j++) {
        const [a, b] = sites[i], [c, d] = sites[j], u = Math.abs(a * d - b * c);
        for (const z of primes(u / gcd(u, b * d))) denominatorPrimes.add(z)
      }
    for (const p of [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
      if (!denominatorPrimes.has(p)) {
        const val = sites.map(([u, v], i) => sites.map(([x, y], j) => {
          if (i === j) return 0;
          const d = u * y - x * v,
            N = v * y,
            G = gcd(Math.abs(d), N);
          return (N / G % p) * inverseMod((d / G % p + p) % p, p) % p
        }));
        const P = (u) => (u % p + p) % p;
        let roots = [];
        for (let i = 0; i < n; i++)
          if (!roots.some(j => val[i][j])) roots.push(i);
        if (roots.length > 1) split++;
        for (const base of roots) {
          const block = [base, ...sites.map((_, i) => i).filter(i => i !== base && val[i][base] !==
            0)];
          const coordinates = block.map(i => i === base ? 0 : inverseMod(val[i][base], p));
          if (new Set(coordinates).size !== block.length) throw Error('block not injective');
          for (let i = 0; i < block.length; i++)
            for (let j = 0; j < block.length; j++)
              if (i !== j) {
                if (P(coordinates[i] - coordinates[j]) !== inverseMod(val[block[i]][block[j]], p)) throw Error('wrong chart');
                charts++
              }
        }
        for (let i = 0; i < n; i++)
          for (let j = 0; j < n; j++)
            for (let k = 0; k < n; k++)
              if (i !== j && j !== k && i !== k) {
                const A = val[i][j],
                  B = val[j][k],
                  C = val[i][k];
                if (P(A * B - C * (A + B)) !== 0) throw Error('triangle');
                triples++
              };
        const sub = sites.slice(2),
          a = sub.map(([u, v]) => ((v % p) * inverseMod(u % p, p)) % p);
        let nz = a.filter(v => v !== 0);
        if (a.includes(1) || new Set(nz).size !== nz.length || a.length - nz.length < n - p)
        throw Error('residue count');
        trials++;
        zeros += a.length - nz.length;
        if (n > p) {
          pressure++;
          if (example === null) example = {
            p,
            sites,
            reciprocal_residues: a
          }
        }
        if (n - p >= 0 && a.length - nz.length === n - p) tight++;
        for (let i = 0; i < a.length; i++)
          for (let j = 0; j < a.length; j++)
            if (i !== j) {
              const [u, v] = sub[i], [x, y] = sub[j];
              const num = v * y,
                den = u * y - x * v,
                g = gcd(Math.abs(den), num),
                q = ((den / g % p) + p) % p,
                recip = (num / g % p) * inverseMod(q, p) % p;
              const lhs = ((a[j] - a[i] + p) * (a[j] + recip)) % p;
              if (lhs !== a[j] * a[j] % p) throw Error('signed pair');
              pairs++
            }
      } total++
  }
  return {
    triples,
    charts,
    split,
    total,
    residue_fields: trials,
    ordered_pair_identities: pairs,
    forced_positive_zero_count_cases: pressure,
    observed_zero_reciprocals: zeros,
    tight_bounds: tight,
    example
  }
};
console.log(JSON.stringify(audit(), null, 2));
