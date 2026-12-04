// Run with: node check_cayley_second_layer.mjs
// Independent finite differences of the full cleared physical triangle.
// Exact rational comparisons with the one-death recurrence for its next coefficient.

// Exact checks of the all-rank Cayley boundary formulas.
// Run with node check_cayley_faces.js. All polynomial arithmetic uses BigInt.

function invariant(condition, message) {
  if (!condition) throw new Error(message);
}

function integralQuotient(numerator, denominator) {
  invariant(numerator % denominator === 0n, "Nonintegral quotient");
  return numerator / denominator;
}

// Scale all pivots as in finite-ranks/finite_rank.cpp. Each live predecessor
// has the same accumulated denominator before the current cell is processed.
function triangularNumerator(rank, rows, cols, argument) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols), u = BigInt(argument);
  let previous = Array(rank + 1).fill(0n);
  let current = Array(rank + 1).fill(0n);
  let diagonalProduct = 1n;
  previous[0] = 1n;
  for (let i = 1; i <= rank; i++) {
    const h = n - k + BigInt(i);
    diagonalProduct *= h;
    for (let j = 0; j <= i; j++) {
      let value, pivot;
      if (j === i) {
        value = m * n * u * current[j - 1] + k * h * previous[j - 1];
        pivot = k * h;
      } else {
        const width = m - BigInt(j);
        const population = BigInt(i - j);
        value = k * h * previous[j];
        if (j > 0) {
          value += width * (population + 1n) * m * n * u * current[j - 1];
          value += k * width * h * previous[j - 1];
        }
        pivot = k * width * h - population * m * n * u;
      }
      if (j > 0) previous[j - 1] = 0n;
      for (let a = j; a < i; a++) previous[a] *= pivot;
      for (let a = 0; a < j; a++) current[a] *= pivot;
      current[j] = value;
    }
    [previous, current] = [current, previous];
  }
  return integralQuotient(previous[rank], k ** (2n * k) * diagonalProduct * (m * n) ** k);
}

// A branch replaces the unvisited pivot with its cleared jump weight. When
// no particles remain, the next stage starts without any positive holding.
function pathNumerator(rank, rows, cols, argument) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols), u = BigInt(argument);
  const factors = [];
  for (let i = 1; i <= rank; i++) {
    for (let j = 0; j < i; j++) {
      factors.push(k * (m - BigInt(j)) * (n - k + BigInt(i)) - m * n * BigInt(i - j) * u);
    }
  }
  let total = 0n, histories = 0;
  function visit(i, j) {
    if (i > rank) {
      total += factors.reduce((product, factor) => product * factor, 1n);
      histories++;
      return;
    }
    if (i === j) {
      visit(i + 1, j);
      return;
    }
    const slot = i * (i - 1) / 2 + j;
    const pivot = factors[slot];
    const h = n - k + BigInt(i);
    factors[slot] = k * h * (m - BigInt(i));
    visit(i + 1, j);
    factors[slot] = k * h * BigInt(i - j);
    visit(i, j + 1);
    factors[slot] = pivot;
  }
  visit(1, 0);
  return { value: integralQuotient(total, (k * m * n) ** k), histories };
}

function leadingRowTerm(rank, cols, argument) {
  const k = BigInt(rank), n = BigInt(cols), u = BigInt(argument);
  let product = 1n;
  for (let i = 1; i < rank; i++) product *= n - k + BigInt(i);
  for (let j = 1; j < rank; j++) product *= k - (k - BigInt(j)) * u;
  for (let i = 2; i < rank; i++) {
    for (let j = 1; j < i; j++) {
      product *= k * (n - k + BigInt(i)) - n * BigInt(i - j) * u;
    }
  }
  return product;
}

function endpoint(rank, rows, cols) {
  const k = BigInt(rank), m = BigInt(rows), n = BigInt(cols);
  let product = 1n;
  for (let i = 1; i < rank; i++) {
    product *= BigInt(i) * (m - BigInt(i)) * (n - k + BigInt(i));
    for (let j = 1; j < i; j++) {
      product *= k * (m - BigInt(j)) * (n - k + BigInt(i)) - m * n * BigInt(i - j);
    }
  }
  return product;
}


// Exact Gaussian rationals (real + i * imaginary) / denominator.

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

class Gaussian {
  constructor(real, imaginary = 0n, denominator = 1n) {
    let a = BigInt(real), b = BigInt(imaginary), c = BigInt(denominator);
    if (c === 0n) throw new Error("zero denominator");
    if (c < 0n) [a, b, c] = [-a, -b, -c];
    const common = gcd(gcd(a, b), c);
    this.re = a / common;
    this.im = b / common;
    this.den = c / common;
  }

  plus(x) {
    return new Gaussian(this.re*x.den + x.re*this.den,
                        this.im*x.den + x.im*this.den, this.den*x.den);
  }

  minus(x) {
    return new Gaussian(this.re*x.den - x.re*this.den,
                        this.im*x.den - x.im*this.den, this.den*x.den);
  }

  times(x) {
    return new Gaussian(this.re*x.re - this.im*x.im,
                        this.re*x.im + this.im*x.re, this.den*x.den);
  }

  over(x) {
    return this.times(new Gaussian(x.re*x.den, -x.im*x.den, x.re*x.re + x.im*x.im));
  }

  normSquared() { return rational(this.re*this.re + this.im*this.im, this.den*this.den); }

  equals(x) { return this.re === x.re && this.im === x.im && this.den === x.den; }

  compareReal(x) {
    if (this.im !== 0n || x.im !== 0n) throw new Error("non-real comparison");
    const difference = this.re*x.den - x.re*this.den;
    return difference > 0n ? 1 : difference < 0n ? -1 : 0;
  }
}

function rational(a, b = 1) { return new Gaussian(a, 0, b); }
const zero = rational(0), one = rational(1);
function check(test, message) { if (!test) throw new Error(message); }



function secondLayerReplay() {
  let coefficientComparisons=0, triangleEvaluations=0;
  for(let k=2;k<=8;k++) {
    const d=k*(k-1)/2;
    let factorial=1n;
    for(let j=2;j<=d-1;j++)factorial*=BigInt(j);
    for(const n of [k,k+1,2*k,4*k])for(const u of [-2,-1,0,1]) {
      let differences=Array.from({length:d},(_,x)=>{
        triangleEvaluations++;
        return triangularNumerator(k,k+x,n,u);
      });
      while(differences.length>1)differences=differences.slice(1).map((a,i)=>a-differences[i]);
      const leading=leadingRowTerm(k,n,u);
      const actual=integralQuotient(differences[0],factorial)-BigInt(d*(d-1)/2)*leading;
      let sumB=zero, g=zero;
      for(let i=1;i<=k;i++) {
        const H=n-k+i;
        const a=rational(n*i,k*H);
        const beta=rational(n*(i-1),k*H);
        const R=one.minus(a.times(rational(u))).over(one.minus(beta.times(rational(u))));
        g=R.times(g).plus(one.minus(R).times(rational(i*(i-1)/2)));
        for(let j=1;j<i;j++) {
          const betaIJ=rational(n*(i-j),k*H);
          sumB=sumB.plus(rational(k).minus(rational(j).over(one.minus(betaIJ.times(rational(u))))));
        }
      }
      const expected=rational(leading).times(sumB.plus(g));
      check(expected.equals(rational(actual)),"second surplus coefficient mismatch");
      coefficientComparisons++;
    }
  }
  return {coefficientComparisons,triangleEvaluations};
}
console.log(JSON.stringify(secondLayerReplay(),null,2));
