'use strict';

// Proves the finite linear algebra claims in ResonantH3AllPolynomialSections.md.
// Arrays of coefficients are in ascending order. Arithmetic is exact in each prime field.
const {createHash} = require('node:crypto');

function assert(condition, message) {
  if (!condition) throw new Error(message);
}

function replay(p) {
  const mod = x => ((x % p) + p) % p;
  function power(x, n) {
    let value = 1;
    while (n) {
      if (n % 2) value = value * x % p;
      x = x * x % p;
      n = Math.floor(n / 2);
    }
    return value;
  }
  const inverse = Array.from({length: p}, (_, x) => x ? power(x, p - 2) : 0);
  const integers = Array.from({length: p}, (_, x) => x);
  const add = (a, b) => Array.from({length: Math.max(a.length, b.length)},
    (_, i) => mod((a[i] || 0) + (b[i] || 0)));
  const scale = (a, k) => a.map(x => mod(x * k));
  function multiply(a, b) {
    const product = Array(a.length + b.length - 1).fill(0);
    for (let i = 0; i < a.length; i++) {
      for (let j = 0; j < b.length; j++) product[i + j] = mod(product[i + j] + a[i] * b[j]);
    }
    return product;
  }
  function value(a, x) {
    let v = 0;
    for (let j = a.length - 1; j >= 0; j--) v = mod(v * x + a[j]);
    return v;
  }
  const derivative = a => a.slice(1).map((v, i) => v * (i + 1) % p);
  const roots = integers.filter(x => mod(7 * x * x - 256) === 0);
  assert(roots.length === 2 && roots[0] !== roots[1], '7s^2 - 256 must split simply');

  function linearSolve(rows, columns) {
    let rank = 0;
    for (let col = 0; col < columns; col++) {
      let pivot = rank;
      while (pivot < rows.length && rows[pivot][col] === 0) pivot++;
      assert(pivot < rows.length, 'The coefficient matrix must have full column rank');
      [rows[rank], rows[pivot]] = [rows[pivot], rows[rank]];
      const a = rows[rank], normalize = inverse[a[col]];
      for (let j = col; j <= columns; j++) a[j] = a[j] * normalize % p;
      for (let i = rank + 1; i < rows.length; i++) {
        const row = rows[i], v = row[col];
        if (!v) continue;
        for (let j = col; j <= columns; j++) row[j] = mod(row[j] - v * a[j]);
      }
      rank++;
    }
    // An augmented pivot in these rows certifies rank(columns+1) in characteristic zero.
    if (rows.slice(rank).some(row => row[columns] !== 0)) return null;
    const coefficients = Array(columns).fill(0);
    for (let i = columns - 1; i >= 0; i--) {
      let v = rows[i][columns];
      for (let j = i + 1; j < columns; j++) v -= rows[i][j] * coefficients[j];
      coefficients[i] = mod(v);
    }
    return coefficients;
  }

  const a = [mod(-16), 0, 1], e = [mod(-25), 0, 1], ae = multiply(a, e);
  const factors = [
    [-5, 1], [5, 1], [-4, 1], [4, 1], [841, 0, mod(-127 * inverse[2]), 0, 1],
    [mod(-181 * inverse[4]), 0, 1], [mod(-109 * inverse[4]), 0, 1]
  ].map(poly => poly.map(mod));
  const t = scale([-208, 0, 4], inverse[9]);
  const known = [
    {mask: 0, degree: 2, abscissa: 't', X: t},
    {mask: 0, degree: 6, abscissa: 'U', X: multiply(multiply(add(t, [6]), add(t, [8])), add(t, [14]))},
    {mask: 112, degree: 2, abscissa: '4(t+2)', X: scale(add(t, [2]), 4)}
  ];
  for (const row of known) row.S = add(scale(multiply(ae, row.X), 2), add(scale(a, 81), scale(e, 144)));

  const transcript = [], counts = {}, survivors = [];
  function record(mask, degree, branch, verdict, witness = null) {
    counts[verdict] = (counts[verdict] || 0) + 1;
    transcript.push([mask, degree, branch, verdict, witness]);
  }

  let twistCount = 0;
  for (let mask = 0; mask < 128; mask++) {
    let delta = [1];
    for (let i = 0; i < factors.length; i++) {
      if ((mask >> i) & 1) delta = multiply(delta, factors[i]);
    }
    if ((delta.length - 1) % 2) continue;
    twistCount++;
    if (mask === 15) {
      assert(delta.toString() === ae.toString(), 'exceptional twist must equal ae');
      continue;
    }
    const K = multiply(ae, delta), k = (K.length - 1) / 2;
    const rootSeries = [1];  // sqrt(K) = s^k sum_j rootSeries[j] s^{-j}
    for (let j = 1; j <= 156; j++) {
      let v = K[K.length - 1 - j] || 0;
      for (let i = 1; i < j; i++) v -= rootSeries[i] * rootSeries[j - i];
      rootSeries[j] = mod(v) * inverse[2] % p;
    }
    for (let degree = 2; degree <= 74; degree += 2) {
      const maxP = degree + 4 - k;
      if (maxP < 0) {
        record(mask, degree, 'none', 'negative auxiliary degree');
        continue;
      }
      const columns = maxP + 1;
      const Scols = Array.from({length: columns}, (_, j) =>
        Array.from({length: k + j + 1}, (_, i) => rootSeries[k + j - i]));
      const rows = [];
      for (let i = 1; i < degree; i++) {
        rows.push([...Array.from({length: columns}, (_, j) => rootSeries[k + j + i]), 0]);
      }
      for (const raw of [4, -4, 5, -5]) {
        const x = mod(raw);
        rows.push([...Scols.map(poly => value(poly, x)), mod(81 * (raw * raw - 16) + 144 * (raw * raw - 25))]);
      }
      const singular = {name: 'singular', rows: []};
      let nonsingular = [{name: 'unit', rows: []}];
      for (const x of roots) {
        const atRoot = value(K, x);
        assert(atRoot !== 0, 'ramified auxiliary root in chosen characteristic');
        const S = Scols.map(poly => value(poly, x));
        const dS = Scols.map(poly => value(derivative(poly), x));
        const P = Array.from({length: columns}, (_, j) => power(x, j));
        const dP = P.map((v, j) => j * v % p * inverse[x] % p);
        singular.rows.push([...S, 0], [...P, 0]);
        const h = integers.find(z => z * z % p === atRoot);
        if (h === undefined) {
          nonsingular = [];
          continue;
        }
        nonsingular = nonsingular.flatMap(previous => [h, p - h].map(z => {
          const dz = value(derivative(K), x) * inverse[2 * z % p] % p;
          const first = S.map((v, j) => mod(v - z * P[j]));
          const second = dS.map((v, j) => mod(v - z * dP[j] - dz * P[j]));
          return {name: previous.name + '_' + z, rows: [...previous.rows, [...first, 0], [...second, 0]]};
        }));
      }

      for (const branch of [singular, ...nonsingular]) {
        const system = [...rows, ...branch.rows].map(row => row.slice());
        const P = linearSolve(system, columns);
        if (!P) {
          record(mask, degree, branch.name, 'augmented rank contradiction');
          continue;
        }
        const S = Array(degree + 5).fill(0);
        for (let j = 0; j < columns; j++) {
          for (let i = 0; i < Scols[j].length; i++) S[i] = mod(S[i] + P[j] * Scols[j][i]);
        }
        let excluded = false;
        for (const x of integers) {
          const A = value(a, x), E = value(e, x);
          if (!A || !E) continue;
          const deltaX = value(delta, x), sx = value(S, x), px = value(P, x);
          const norm = mod(sx * sx - A * E % p * deltaX % p * px % p * px);
          if (norm !== mod((81 * A - 144 * E) ** 2)) {
            record(mask, degree, branch.name, 'norm contradiction', x);
            excluded = true;
            break;
          }
          const X = mod(sx - 81 * A - 144 * E) * inverse[2 * A * E % p] % p;
          const z = mod(4 * x * x - 208);
          const Cnum = mod(z + 135) * mod(z * z + 135 * z + 48 * 81) % p; // Cnum / 648^2
          const third = mod(648 * 648 + Cnum * X) * deltaX % p;
          if (third && power(third, (p - 1) / 2) !== 1) {
            record(mask, degree, branch.name, 'third factor nonsquare', x);
            excluded = true;
            break;
          }
        }
        if (excluded) continue;
        const control = known.find(r => r.mask === mask && r.degree === degree && r.S.toString() === S.toString());
        assert(control, 'unexpected section survived');
        survivors.push([mask, degree, branch.name, control.abscissa]);
        record(mask, degree, branch.name, 'known section', control.abscissa);
      }
    }
  }
  assert(twistCount === 64, 'twist count');
  assert(survivors.length === 3 && new Set(survivors.map(s => s[3])).size === 3, 'exact surviving sections');
  return {prime: p, twists: twistCount, degrees: 37, algebraicallyExcludedMask: 15, counts, survivors,
    orderedBranchTranscriptSHA256: createHash('sha256').update(JSON.stringify(transcript)).digest('hex')};
}

const receipt = {field: 'Q(T)', variable: 's=4T, t=(4*s^2-208)/9', degreeBound: 74,
  primes: [1009, 1033].map(replay), polynomialAbscissas: ['0', '9', 't', '4(t+2)', '(t+6)(t+8)(t+14)']};
console.log(JSON.stringify(receipt, null, 2));
