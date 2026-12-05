// Exact integer and finite-field replay for the five-site field obstruction.
'use strict';

function trim(p) {
  while (p.length && p.at(-1) === 0n) p.pop();
  return p;
}
function add(a, b, sign = 1n) {
  return trim(Array.from({length: Math.max(a.length, b.length)},
    (_, i) => (a[i] ?? 0n) + sign * (b[i] ?? 0n)));
}
function multiply(a, b) {
  if (!a.length || !b.length) return [];
  const out = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) out[i + j] += a[i] * b[j];
  return trim(out);
}
function mod(a, p) { return (a % p + p) % p; }
function powMod(a, n, p) {
  let v = 1n;
  while (n > 0n) {
    if ((n & 1n) !== 0n) v = v * a % p;
    a = a * a % p;
    n >>= 1n;
  }
  return v;
}
function reduce(a, f, p = 0n) {
  const coeff = v => p ? mod(v, p) : v;
  const v = trim(a.map(coeff));
  if (!f.length || (!p && f.at(-1) !== 1n)) throw Error('invalid divisor');
  const inv = p ? powMod(f.at(-1), p - 2n, p) : 1n;
  while (v.length >= f.length) {
    const j = v.length - f.length, c = coeff(v.at(-1) * inv);
    for (let i = 0; i < f.length; i++) v[i + j] = coeff(v[i + j] - c * f[i]);
    trim(v);
  }
  return v;
}
function gcdPoly(a, b, p) {
  a = trim(a.map(x => mod(x, p)));
  b = trim(b.map(x => mod(x, p)));
  while (b.length) [a, b] = [b, reduce(a, b, p)];
  const inverse = powMod(a.at(-1), p - 2n, p);
  return a.map(x => mod(x * inverse, p));
}
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a >= 0n ? a : -a;
}
function determinant(input) {
  const a = input.map(r => [...r]);
  let previous = 1n, sign = 1n;
  for (let k = 0; k + 1 < a.length; k++) {
    const i = a.findIndex((r, i) => i >= k && r[k] !== 0n);
    if (i < 0) return 0n;
    if (i !== k) { [a[k], a[i]] = [a[i], a[k]]; sign = -sign; }
    const pivot = a[k][k];
    for (let i = k + 1; i < a.length; i++) {
      for (let j = k + 1; j < a.length; j++) {
        const numerator = pivot * a[i][j] - a[i][k] * a[k][j];
        if (numerator % previous) throw Error('inexact determinant pivot');
        a[i][j] = numerator / previous;
      }
    }
    previous = pivot;
  }
  return sign * a.at(-1).at(-1);
}
function norm(poly, f) {
  const n = f.length - 1;
  const matrix = Array.from({length: n}, () => Array(n).fill(0n));
  let residue = reduce(poly, f);
  for (let j = 0; j < n; j++) {
    for (let i = 0; i < residue.length; i++) matrix[i][j] = residue[i];
    residue = reduce([0n, ...residue], f);
  }
  return determinant(matrix);
}
function slope(n) {
  let v = [[1n], [], []], sum = [[], [], []];
  for (let j = 0; j < n; j++) {
    sum = sum.map((entry, i) => add(entry, v[i]));
    v = [multiply([0n, 1n], v[2]), add(v[0], v[2], -1n), add(v[1], v[2], -1n)];
  }
  return sum;
}
function square(v) {
  const raw = Array.from({length: 5}, () => []);
  for (let i = 0; i <= 2; i++)
    for (let j = 0; j <= 2; j++) raw[i + j] = add(raw[i + j], multiply(v[i], v[j]));
  for (let k = 4; k >= 3; k--) {
    raw[k - 3] = add(raw[k - 3], multiply([0n, 1n], raw[k]));
    raw[k - 2] = add(raw[k - 2], raw[k], -1n);
    raw[k - 1] = add(raw[k - 1], raw[k], -1n);
  }
  return raw.slice(0, 3);
}
function minor(a, b) { return add(multiply(a[1], b[2]), multiply(b[1], a[2]), -1n); }
function equal(a, b) { return a.length === b.length && a.every((v, i) => v === b[i]); }
function insist(test, message) { if (!test) throw Error(message); }
function primeByTrial(p) {
  if (p < 2n) return false;
  for (let d = 2n; d * d <= p; d++) if (p % d === 0n) return false;
  return true;
}
function quadraticExamples() {
  const source = [
    [[1,4,14,33], 11,9,5], [[0,4,14,33],19,16,8], [[0,1,14,33],23,13,3],
    [[0,1,4,33],5,3,3], [[0,1,4,14],17,5,14]
  ];
  for (const [sites, q, tr, nr] of source) {
    const p = BigInt(q), s = BigInt(tr), v = BigInt(nr);
    insist(primeByTrial(p), 'base field prime');
    for (let y = 0n; y < p; y++) insist(mod(y*y - s*y + v,p) !== 0n, 'reducible quadratic');
    const powers = [[1n,0n]];
    for (let i = 1; i <= Math.max(...sites); i++) {
      const [u,w] = powers.at(-1);
      powers.push([mod(-v*w,p), mod(u + s*w,p)]);
    }
    const pts = sites.map(i => powers[i]);
    insist(new Set(pts.map(String)).size === sites.length, 'repeated powers');
    const [[a,b],[c,d]] = pts;
    for (const [u,w] of pts) insist(mod((c-a)*(w-b) - (d-b)*(u-a),p) === 0n, 'not on a line');
  }
  return source;
}
function verify() {
  const p = 10716061n;
  insist(primeByTrial(p), 'exceptional characteristic composite');
  const a = slope(14), b = slope(33);
  const F = minor(a,square(a)), G = minor(a,b), H = minor(b,square(b));
  const norms = [norm(G,F), norm(H,F)];
  insist(gcd(...norms) === p**3n, 'integer norm gcd');
  const J = gcdPoly(F,G,p);
  insist(equal(J,[9669951n,5980963n,5971505n,1n]), 'modular gcd');
  const roots = [[978300n,7676948n,6304261n], [846598n,7725561n,8319461n],
    [8891162n,6029613n,6808400n]];
  const [x,y,z] = roots;
  // Check all coefficients of (Z-x)(Z-y)(Z-z)=Z³+Z²+Z-T, including multiplicities.
  insist(!reduce(add([1n], add(add(x,y),z)),J,p).length, 'sum of roots');
  insist(!reduce(add(add(add(multiply(x,y),multiply(x,z)),multiply(y,z)),[1n],-1n),J,p).length, 'pair sum');
  insist(!reduce(add(multiply(multiply(x,y),z),[0n,1n],-1n),J,p).length, 'root product');
  // The first two roots have identical R4, R14, and R33 modulo J.
  function evalSlope(v,r) { return reduce(add(v[0], multiply(r, add(v[1], multiply(r,v[2])))),J,p); }
  for (const i of [4,14,33]) insist(equal(evalSlope(slope(i),x),evalSlope(slope(i),y)), 'slope separation');
  const diff = reduce(add(x,y,-1n),J,p);
  insist(equal(gcdPoly(diff,J,p),[1n]), 'the exceptional roots coincide');
  const omitted = [[4,41,2,11],[14,7,2,4],[33,11,2,7]];
  for (const [skip,q,u,v] of omitted) {
    const val = (s,k) => Array.from({length:k}).reduce(a => (a*s+1) % q, 0);
    for (const j of [4,14,33,54]) if (j !== skip)
      insist(val(u,j) === val(v,j), 'proper-subalgebra collision');
  }
  const row = [0,1,4,14,33], sums = new Set();
  for (let i = 0; i < row.length; i++)
    for (let j = i; j < row.length; j++)
      for (let k = j; k < row.length; k++) sums.add(row[i]+row[j]+row[k]);
  insist(sums.size === 35, 'B3 collision');
  return {row, distinct_triple_sums: sums.size, exceptional_prime: Number(p), norms: norms.map(String),
    quotient: J.map(Number), split_roots: roots.map(r=>r.map(Number)), four_site_examples: quadraticExamples(),
    essential_decoder_generators: [4,14,33,54]};
}
function powerInQuotient(a, n, relation, p) {
  let out = [1n];
  while (n > 0n) {
    if (n & 1n) out = reduce(multiply(out,a),relation,p);
    a = reduce(multiply(a,a),relation,p);
    n >>= 1n;
  }
  return out;
}
function conductorCheck() {
  const p=10716061n, J=[9669951n,5980963n,5971505n,1n], T=[0n,1n];
  const x=[978300n,7676948n,6304261n], y=[846598n,7725561n,8319461n];
  const minpolys=[[10716060n,7666716n,8712829n,1n],[10716060n,2003232n,3049345n,1n]];
  insist(equal(gcdPoly(J,add(powerInQuotient(T,p,J,p),T,-1n),p),[1n]), 'J is reducible');
  for (const [i,r] of [x,y].entries()) {
    let value=[];
    for (const c of minpolys[i].slice().reverse()) {
      value=reduce(add([c],multiply(value,r)),J,p);
    }
    insist(!value.length,'incorrect minimal polynomial');
    const cubic=add(multiply(r,multiply(r,r)),add(multiply(r,r),r));
    insist(!reduce(add(cubic,T,-1n),J,p).length,'root does not generate T');
  }
  const period=p*p+p+1n, divisors=[3n,37n,595411n,1737523n];
  insist(divisors.every(primeByTrial) && divisors.reduce((a,b)=>a*b,1n)===period,'incomplete factorization');
  for (const r of [x,y,reduce(multiply(x,powerInQuotient(y,period-1n,J,p)),J,p)]) {
    insist(equal(powerInQuotient(r,period,J,p),[1n]),'incorrect exponent');
    for (const d of divisors)
      insist(!equal(powerInQuotient(r,period/d,J,p),[1n]),'incorrect order');
  }
  return { residue_degree: 3, additive_index: String(p**3n), conductor_characteristic: Number(p),
    residue_minpolys: minpolys.map(q=>q.map(Number)), common_order: String(period),
    prime_factors: divisors.map(Number), max_exceptional_residues: Number(p+1n) };
}
function singerCheck() {
  const p=10716061n, L=p*p+p+1n, J=[9669951n,5980963n,5971505n,1n], T=[0n,1n];
  const x=[978300n,7676948n,6304261n], y=[846598n,7725561n,8319461n];
  const mul = (v,w) => reduce(multiply(v,w),J,p);
  const inverse = v => powerInQuotient(v,p**3n-2n,J,p);
  const power = (v,n) => powerInQuotient(v,n,J,p);
  const sum = (v,w,sign=1n) => reduce(add(v,w,sign),J,p);
  insist(equal(power(x,L-p),y),'inverse Frobenius identity');
  const c=mul(sum(y,[1n],-1n),inverse(sum(x,[1n],-1n))), d=sum([1n],c,-1n);
  insist(equal(mul(power(d,p),c),[1n]) && !sum(power(c,p),power(d,p+1n)).length,'norm identity');
  const w=inverse(sum([1n],sum(x,y))), a=power(w,p), b=power(w,p*p);
  insist(equal(a,mul(y,w)) && equal(b,mul(x,w)),'normalized trace conjugates');
  const f=[-1606226n,1n,-1n,1n];
  const value=sum(sum(mul(w,mul(w,w)),mul(w,w),-1n),sum(w,[-1606226n]));
  insist(!value.length && equal(gcdPoly(f,add(powerInQuotient(T,p,f,p),T,-1n),p),[1n]),'model cubic');
  const ranks=[0,1,4,14,33,54].map(i=>({i, coeff:powerInQuotient(T,BigInt(i),f,p).map(Number)}));
  insist(ranks.slice(0,5).every(v=>v.coeff.length<=2) && ranks.at(-1).coeff.length===3,'projective sites');
  return {prime:Number(p), period:String(L), exceptional_size:Number(p+1n), model_cubic:f.map(Number),
    normalized_generator:w.map(Number), frobenius_exponent:String(L-p), exponents:ranks};
}
console.log(JSON.stringify({five_site:verify(),conductor:conductorCheck(),singer:singerCheck()}));
