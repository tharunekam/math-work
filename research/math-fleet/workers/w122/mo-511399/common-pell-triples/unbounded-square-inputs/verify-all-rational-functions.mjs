import assert from 'node:assert/strict';

// Coefficient arrays are in increasing order. The zero polynomial is [].
function enumerate(p, k) {
  const mod = value => (value % p + p) % p;
  const inverse = Array(p).fill(0);
  const squareRoots = new Map();
  for (let i = 1; i < p; i++) {
    for (let j = 1; j < p; j++) if (i * j % p === 1) inverse[i] = j;
    squareRoots.set(i * i % p, i);
  }
  function trim(poly) {
    while (poly.length && poly.at(-1) === 0) poly.pop();
    return poly;
  }
  const scale = (poly, n) => trim(poly.map(value => mod(n * value)));
  const add = (a, b) => trim(Array.from({length: Math.max(a.length, b.length)},
    (_, i) => mod((a[i] || 0) + (b[i] || 0))));
  const subtract = (a, b) => add(a, scale(b, -1));
  const monic = poly => scale(poly, inverse[poly.at(-1)]);
  function multiply(a, b) {
    if (!a.length || !b.length) return [];
    const product = Array(a.length + b.length - 1).fill(0);
    for (let i = 0; i < a.length; i++) {
      for (let j = 0; j < b.length; j++) product[i+j] = mod(product[i+j] + a[i] * b[j]);
    }
    return trim(product);
  }
  function divide(dividend, divisor) {
    assert(divisor.length);
    const remainder = dividend.slice();
    const quotient = Array(Math.max(0, remainder.length - divisor.length + 1)).fill(0);
    while (remainder.length >= divisor.length) {
      const degree = remainder.length - divisor.length;
      const coefficient = remainder.at(-1) * inverse[divisor.at(-1)] % p;
      quotient[degree] = coefficient;
      for (let i = 0; i < divisor.length; i++) {
        remainder[i+degree] = mod(remainder[i+degree] - coefficient * divisor[i]);
      }
      trim(remainder);
    }
    return [quotient, remainder];
  }
  function polynomialPartOfMonicSquareRoot(poly) {
    const degree = (poly.length - 1) / 2;
    const root = Array(degree + 1).fill(0);
    root[degree] = 1;
    for (let j = degree - 1; j >= 0; j--) {
      const known = multiply(root, root)[degree+j] || 0;
      root[j] = mod(((poly[degree+j] || 0) - known) * inverse[2]);
    }
    return root;
  }
  const m = k * inverse[mod(k-4)] % p;
  const V = [1,2], W = [mod(2*m-1),mod(2*m)];
  const c = [mod(2*k+1),mod(k*k+2*k),mod(k*k)];
  const factors = [[1,1],[2*inverse[k]%p,1],monic(V),monic(W),monic(subtract(c,[2]))];
  const sheets = [[1],V,W,multiply(V,W)];
  const product = factors.reduce(multiply,[1]);
  let r = product, s = trim(product.slice(1).map((value,i) => mod((i+1)*value)));
  while (s.length) [r,s] = [s,divide(r,s)[1]];
  assert.equal(r.length,1);
  const survivors = [];
  let tested = 0, convergents = 0;
  for (let mask = 1; mask < 32; mask++) {
    const D = factors.reduce((value, factor, i) =>
      mask & (1 << i) ? multiply(value, factor) : value, [1]);
    if (D.length % 2 === 0) continue;
    const a0 = polynomialPartOfMonicSquareRoot(D);
    let P = [], Q = [1], a = a0;
    let oldF = [1], f = a, oldT = [], t = [1];
    while (f.length - 1 <= 28) {
      convergents++;
      const nextP = subtract(multiply(a,Q),P);
      const [nextQ,remainder] = divide(subtract(D,multiply(nextP,nextP)),Q);
      assert.equal(remainder.length,0);
      if (nextQ.length === 1) {
        const norm = subtract(multiply(f,f),multiply(D,multiply(t,t)));
        assert.equal(norm.length,1);
        if (squareRoots.has(norm[0])) {
          for (const sign of [-1,1]) {
            const normalized = scale(f,sign*inverse[squareRoots.get(norm[0])]);
            const x = scale(subtract(normalized,[3]),inverse[4]);
            const target = multiply(multiply(add([1],x),add([1],scale(x,2))),add([1],multiply(c,x)));
            tested++;
            for (const [sheet,denominator] of sheets.entries()) {
              const [quotient,rem] = divide(target,denominator);
              if (rem.length || quotient.length % 2 === 0 || !squareRoots.has(quotient.at(-1))) continue;
              const normalizedQuotient = monic(quotient);
              const root = polynomialPartOfMonicSquareRoot(normalizedQuotient);
              if (!subtract(multiply(root,root),normalizedQuotient).length) survivors.push({mask,x,sheet});
            }
          }
        }
      }
      a = divide(add(a0,nextP),nextQ)[0];
      P = nextP;
      Q = nextQ;
      [oldF,f] = [f,add(multiply(a,f),oldF)];
      [oldT,t] = [t,add(multiply(a,t),oldT)];
    }
  }
  return {convergents,tested,survivors};
}

const orbit=[];
let z=3,s=2;
do {
  orbit.push([z,s]);
  [z,s]=[(17*z+24*s)%17,(12*z+17*s)%17];
} while (z!==3 || s!==2);
assert.deepEqual(orbit,[[3,2],[14,2],[14,15],[3,15]]);
assert.deepEqual(orbit.map(([z,s]) => (2+2*z*(s===2?9:8))%17),[5,16,5,16]);
const expected=[{"convergents":316,"tested":582,"survivors":[{"mask":5,"x":[0,1],"sheet":1},{"mask":9,"x":[4,5],"sheet":2},{"mask":19,"x":[4,9,4],"sheet":0}]},{"convergents":316,"tested":582,"survivors":[{"mask":5,"x":[0,1],"sheet":1},{"mask":9,"x":[6,7],"sheet":2},{"mask":19,"x":[15,8,9],"sheet":0}]}];
for(const [i,k] of [5,16].entries()){
  const actual=enumerate(17,k);
  assert.deepEqual(actual,expected[i]);
  console.log('Verified k =',k, 'with',actual.convergents,'convergents and',actual.tested,'signed candidates.');
}
