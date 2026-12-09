'use strict';

// Exact algebra and rational-circle fixtures for ThreeContactGeometry.lean.
function run() {
  const one = new Map([['', 1n]]);
  const variable = name => new Map([[name, 1n]]);
  const add = (...terms) => {
    const result = new Map();
    for (const term of terms) for (const [monomial, coefficient] of term) {
      const value = (result.get(monomial) || 0n) + coefficient;
      if (value) result.set(monomial, value);
      else result.delete(monomial);
    }
    return result;
  };
  const scale = (term, coefficient) =>
    new Map([...term].map(([monomial, value]) => [monomial, value * coefficient]));
  const subtract = (left, right) => add(left, scale(right, -1n));
  const multiply = (...terms) => terms.reduce((left, right) => {
    const result = new Map();
    for (const [a, x] of left) for (const [b, y] of right) {
      const monomial = [...a, ...b].sort().join('');
      const value = (result.get(monomial) || 0n) + x * y;
      if (value) result.set(monomial, value);
      else result.delete(monomial);
    }
    return result;
  }, one);
  const square = term => multiply(term, term);
  const dot = (left, right) =>
    add(multiply(left[0], right[0]), multiply(left[1], right[1]));
  const determinant = (left, right) =>
    subtract(multiply(left[0], right[1]), multiply(left[1], right[0]));
  const A = ['a', 'b'].map(variable);
  const B = ['c', 'd'].map(variable);
  const C = ['e', 'f'].map(variable);
  const V = ['x', 'y'].map(variable);
  const W = ['p', 'q'].map(variable);
  const T = A.map((entry, index) => add(entry, B[index]));
  const difference = A.map((entry, index) => subtract(entry, B[index]));
  const alpha = variable('k');
  const beta = variable('l');
  const middle = A.map((entry, index) =>
    add(multiply(alpha, entry), multiply(beta, C[index])));
  const identities = [];
  function verify(name, left, right) {
    if (subtract(left, right).size) throw Error(name + ' failed polynomial identity');
    identities.push(name);
  }
  verify('two-vector Gram',
    add(square(dot(A, B)), square(determinant(A, B))),
    multiply(dot(A, A), dot(B, B)));
  for (let coordinate = 0; coordinate < 2; coordinate++) {
    verify('Cramer coordinate ' + coordinate,
      multiply(B[coordinate], determinant(A, C)),
      add(multiply(determinant(B, C), A[coordinate]),
        multiply(determinant(A, B), C[coordinate])));
  }
  verify('half-plane determinant order',
    multiply(dot(W, B), determinant(A, C)),
    add(multiply(dot(W, A), determinant(B, C)),
      multiply(dot(W, C), determinant(A, B))));
  verify('adjacent dot sum',
    subtract(add(dot(A, middle), dot(middle, C)),
      multiply(add(alpha, beta), add(one, dot(A, C)))),
    add(multiply(alpha, subtract(dot(A, A), one)),
      multiply(beta, subtract(dot(C, C), one))));
  verify('first perpendicular coordinate',
    multiply(determinant(V, T), difference[0]),
    subtract(multiply(T[1], dot(V, difference)),
      multiply(V[1], dot(T, difference))));
  verify('second perpendicular coordinate',
    multiply(determinant(V, T), difference[1]),
    subtract(multiply(V[0], dot(T, difference)),
      multiply(T[0], dot(V, difference))));
  verify('parallel Gram',
    subtract(square(dot(V, T)), multiply(dot(V, V), dot(T, T))),
    scale(square(determinant(V, T)), -1n));
  verify('parallel mixed projection',
    subtract(multiply(dot(V, T), dot(T, C)),
      multiply(dot(T, T), dot(V, C))),
    multiply(determinant(V, T), determinant(T, C)));

  const gcd = (a, b) => {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b) [a, b] = [b, a % b];
    return a;
  };
  const points = new Map();
  for (let p = -6n; p <= 6n; p++) for (let q = 1n; q <= 6n; q++) {
    const raw = [q*q-p*p, 2n*p*q, q*q+p*p];
    const divisor = gcd(gcd(raw[0], raw[1]), raw[2]);
    const point = raw.map(value => value / divisor);
    points.set(point.join(','), point);
  }
  const bank = [...points.values()];
  const det = (a, b) => a[0]*b[1]-a[1]*b[0];
  const squared = (a, b) => [
    2n*(a[2]*b[2]-a[0]*b[0]-a[1]*b[1]), a[2]*b[2]
  ];
  const less = (left, right) => left[0]*right[1] < right[0]*left[1];
  let triples = 0;
  const middleCounts = [0, 0, 0];
  for (let i = 0; i < bank.length; i++) {
    for (let j = i + 1; j < bank.length; j++) {
      for (let k = j + 1; k < bank.length; k++) {
        const [a, b, c] = [bank[i], bank[j], bank[k]];
        if (![squared(a, b), squared(a, c), squared(b, c)]
          .every(distance => distance[0] > 0n && distance[0] < 3n*distance[1])) continue;
        const normal = [0, 1].map(axis =>
          a[axis]*b[2]*c[2]+b[axis]*a[2]*c[2]+c[axis]*a[2]*b[2]);
        if (![a, b, c].every(point => point[0]*normal[0]+point[1]*normal[1] > 0n)) {
          throw Error('rational half-plane fixture failed');
        }
        let found = 0;
        [[a, b, c], [b, a, c], [a, c, b]].forEach(([first, middle, last], index) => {
          const firstDet = det(first, middle);
          const lastDet = det(middle, last);
          const outerDet = det(first, last);
          if (firstDet*outerDet <= 0n || lastDet*outerDet <= 0n) return;
          found++;
          middleCounts[index]++;
          const denominator = middle[2]*outerDet;
          const numerator = lastDet*first[2]+firstDet*last[2];
          if ((numerator-denominator)*denominator <= 0n) {
            throw Error('positive cone has incorrect total weight');
          }
          for (const axis of [0, 1]) {
            if (middle[axis]*outerDet !== lastDet*first[axis]+firstDet*last[axis]) {
              throw Error('rational Cramer fixture failed');
            }
          }
          if (!less(squared(first, middle), squared(first, last)) ||
              !less(squared(middle, last), squared(first, last))) {
            throw Error('adjacent rational chord was not shorter');
          }
        });
        if (found !== 1) throw Error('rational middle selection was not unique');
        triples++;
      }
    }
  }
  return {exactPolynomialIdentities: identities, rationalUnitSites: bank.length,
    strictThreeContactFixtures: triples, middleCounts, violations: 0,
    leanCompilation: 'pending native verification'};
}
module.exports = {run};
if (require.main === module) console.log(JSON.stringify(run()));
