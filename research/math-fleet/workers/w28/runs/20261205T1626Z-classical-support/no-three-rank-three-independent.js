// Independent finite-support replay. All bounds, products, logs and lattice
// calculations use BigInt. This version uses the base-2 Fermat filter alone.
"use strict";

const scale = 10n ** 40n;

function check(value, message) {
  if (!value) throw Error(message);
}

function smallPrime(n) {
  if (n < 2) return false;
  for (let d = 2; d*d <= n; d++) if (n % d === 0) return false;
  return true;
}

function power(base, exponent, modulus) {
  let value = 1n;
  for (base %= modulus; exponent; exponent >>= 1n) {
    if (exponent & 1n) value = value * base % modulus;
    base = base * base % modulus;
  }
  return value;
}

function residue(a, modulus) {
  return (a % modulus + modulus) % modulus;
}

function ceilDiv(a, b) {
  return (a + b - 1n) / b;
}

function grid(r, s, height, cutoff) {
  const bound = 2n ** BigInt(height);
  check(cutoff < bound, "cutoff exceeds box");
  function powers(b) {
    const values = [];
    let x = 1n;
    while (x < bound) { values.push(x); x *= b; }
    return [values, x];
  }
  const [rp, x] = powers(r), [sp, y] = powers(s);
  let omitted = ceilDiv(scale*r*s*(x*y + bound*y + bound*x),
                        (r-1n)*(s-1n)*bound*x*y);
  const trial = Array.from({length: 149}, (_, j) => j + 2).filter(smallPrime).map(BigInt);
  const primes = [];
  for (let a = 1; a <= height; a++) {
    for (const rb of rp) for (const sc of sp) {
      const p = 1n + (1n << BigInt(a))*rb*sc;
      if (p === 3n || p === r || p === s) continue;
      if (trial.some(q => p !== q && p % q === 0n) || power(2n, p-1n, p) !== 1n) continue;
      if (p <= cutoff) primes.push(p);
      else omitted += ceilDiv(scale, p);
    }
  }
  primes.sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  check(omitted < scale && new Set(primes).size === primes.length, "invalid grid");
  const lower = Array(primes.length + 1);
  lower[primes.length] = scale - omitted;
  for (let j = primes.length-1; j >= 0; j--) lower[j] = lower[j+1]*(primes[j]-1n)/primes[j];
  return [primes, lower];
}

function bezout(a, b) {
  if (b === 0n) return [a, 1n, 0n];
  const [d, x, y] = bezout(b, a % b);
  return [d, y, x - a/b*y];
}

function congruenceRow(r, s, p) {
  const order = p - 1n, factors = [];
  let rest = order;
  for (const q of [2n,r,s]) {
    let qe = 1n;
    while (rest % q === 0n) { rest /= q; qe *= q; }
    if (qe > 1n) factors.push([q, qe]);
  }
  check(rest === 1n, "incomplete factorization of p-1");
  let g;
  for (g = 2n; g < 400n && g < p; g++) {
    if (power(g, order, p) === 1n &&
        factors.every(([q]) => power(g, order/q, p) !== 1n)) break;
  }
  if (g >= 400n || g >= p) return null;

  function logarithm(base) {
    let answer = 0n, modulus = 1n;
    for (const [q, qe] of factors) {
      const root = power(g, order/q, p), digits = new Map();
      for (let i = 0n, v = 1n; i < q; i++, v = v*root % p) digits.set(v, i);
      let sum = 0n;
      for (let place = 1n; place < qe; place *= q) {
        const reduced = base*power(g, residue(-sum, order), p) % p;
        const digit = digits.get(power(reduced, order/(q*place), p));
        check(digit !== undefined, "missing logarithm digit");
        sum += place*digit;
      }
      const [d, inverse] = bezout(modulus, qe);
      check(d === 1n, "noncoprime CRT moduli");
      answer += modulus*residue((sum-answer)*inverse, qe);
      modulus *= qe;
    }
    check(modulus === order && power(g, answer, p) === base % p, "incorrect logarithm");
    return answer;
  }
  return [order, [2n,r,s].map(logarithm)];
}

const dot = (b, w) => b[0]*w[0] + b[1]*w[1] + b[2]*w[2];
const forces = (basis, [n,w]) => basis.every(b => dot(b,w) % n === 0n);

function determinant([[a,b,c],[d,e,f],[g,h,i]]) {
  return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g);
}

function intersect(basis, row) {
  const [n, w] = row, values = basis.map(b => residue(dot(b,w), n));
  const index = n / values.reduce((a,b) => bezout(a,b)[0], n);
  const result = basis.slice();
  for (const j of [1,2]) {
    if (!values[j]) continue;
    const [d,x,y] = bezout(values[0], values[j]);
    const u = result[0], v = result[j];
    result[0] = u.map((t,i) => x*t + y*v[i]);
    result[j] = u.map((t,i) => values[0]/d*v[i] - values[j]/d*t);
    values[0] = d;
    values[j] = 0n;
  }
  result[0] = result[0].map(t => t*index);
  check(forces(result,row) && determinant(result) === index*determinant(basis), "wrong lattice");
  return result;
}

function verify(r, s, height, cutoff) {
  const [primes, lower] = grid(r, s, height, cutoff);
  const baseline = 4n*r*s - 1n;
  const rows = [];
  let nodes = 0, unresolved = 0, prunes = 0, completions = 0;
  function visit(j, a, d, basis, excluded) {
    nodes++;
    if (2n*a <= d) return;
    if (2n*a === d+1n && (d+1n) % (r*s) === 0n) completions++;
    const p = primes[j] || cutoff+1n;
    const minimum = d*p > baseline ? d*p : baseline;
    if (2n*minimum*a*lower[j] > (minimum+1n)*d*scale) return;
    if (j === primes.length) { unresolved++; return; }
    if (rows[j] === undefined) rows[j] = congruenceRow(r,s,p);
    const row = rows[j];
    if (!row) {
      visit(j+1, a*(p-1n), d*p, basis, excluded);
      visit(j+1, a, d, basis, excluded);
      return;
    }
    const included = intersect(basis, row);
    if (excluded.some(w => forces(included,w))) prunes++;
    else visit(j+1, a*(p-1n), d*p, included, excluded);
    if (forces(basis,row)) prunes++;
    else visit(j+1, a, d, basis, excluded.concat([row]));
  }
  const basis = [[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
  const excluded = r === 3n ? [] : [[2n, [2n,r,s].map(b => b%3n === 1n ? 0n : 1n)]];
  visit(0,1n,1n,basis,excluded);
  console.log(String(r), String(s), height, String(cutoff), primes.length,
              nodes, prunes, completions, unresolved);
  check(!unresolved && !completions, "uncertified support");
  return nodes;
}

const pairs = [];
for (let s = 5; s < 101; s++) if (smallPrime(s)) pairs.push([3,s]);
pairs.push([5,7], [5,11], [5,13]);
console.log("r s height cutoff grid nodes prunes completions unresolved");
let total = 0;
for (const [r,s] of pairs) {
  const [height,cutoff] = r === 3 && s === 23 ? [80,10n**20n] :
                          r === 3 && s === 11 ? [64,10n**16n] : [16,10000n];
  total += verify(BigInt(r),BigInt(s),height,cutoff);
}
console.log("pairs", pairs.length, "total nodes", total);
