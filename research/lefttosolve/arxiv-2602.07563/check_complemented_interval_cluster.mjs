// Run with: node check_complemented_interval_cluster.mjs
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

function physical(k,m,n,u) {
  let future = Array(k+1).fill(one);
  for (let i=k; i>=1; i--) {
    const current = Array(i+1);
    for (let d=i; d>=0; d--) {
      let next = rational(m-i,m-d).times(future[d]);
      if (d<i) next = next.plus(rational(i-d,m-d).times(current[d+1]));
      const holding = rational(m*n*(i-d),k*(n-k+i)*(m-d));
      current[d] = next.over(one.minus(holding.times(u)));
    }
    future=current;
  }
  return future[0];
}

// Each augmentation from birthplace i starts at j >= i and covers j,...,k.
function complemented(k,m,n,u) {
  const unit = [], K = [], rate = [], interaction = [];
  let prefactor=one;
  for (let i=1; i<=k; i++) {
    const w=rational(m*n,k*(n-k+i));
    unit[i]=one.minus(u.times(w));
    K[i]=one.over(unit[i]);
    rate[i]=rational(m-i).plus(rational(i).times(unit[i]));
    interaction[i]=zero.minus(unit[i]).over(rate[i]);
    prefactor=prefactor.times(rational(m-i).over(rate[i]));
  }
  const tail=one.minus(K[k]);
  for (let i=1; i<=k; i++) prefactor=prefactor.times(tail);
  const counts=Array(k+1).fill(0);
  let sum=zero, configurations=0;
  function visit(i,weight) {
    if (i>k) {
      configurations++;
      let term=weight;
      for (let j=1; j<=k; j++) term=term.over(one.plus(interaction[j].times(rational(counts[j]))));
      sum=sum.plus(term);
      return;
    }
    visit(i+1,weight);
    for (let j=i; j<=k; j++) {
      for(let h=j; h<=k; h++) counts[h]++;
      const unscaled=j===i ? K[i] : K[j].minus(K[j-1]);
      visit(i+1,weight.times(unscaled.over(tail)));
      for(let h=j; h<=k; h++) counts[h]--;
    }
  }
  visit(1,one);
  return {total:prefactor.times(sum), configurations};
}

function replay() {
  // Imaginary parts at the positive-real-tilt samples avoid accidental
  // K_i poles. The real sample is strictly negative.
  const points=[rational(-1),rational(-1,3),new Gaussian(0,1),
                new Gaussian(1,1,3),new Gaussian(3,4,5),new Gaussian(999,1,1000)];
  let boards=0, comparisons=0, configurations=0;
  for (let k=1; k<=5; k++) {
    for (const m of new Set([k+1,2*k,17*k])) {
      for (const n of new Set([k,k+1,2*k,5*k])) {
        boards++;
        for (const u of points) {
          const result=complemented(k,m,n,u);
          check(result.total.equals(physical(k,m,n,u)), "complemented / physical mismatch");
          configurations+=result.configurations;
          comparisons++;
        }
      }
    }
  }
  return {boards,comparisons,configurations};
}

console.log(JSON.stringify(replay(),null,2));
