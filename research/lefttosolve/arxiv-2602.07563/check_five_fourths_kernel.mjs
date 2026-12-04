// Run with: node check_five_fourths_kernel.mjs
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

// Exact local tests; the proof in FIVE_FOURTHS_FULL_DISK.md uses a
// Gaussian-series bound and an infinite power-tail sum analytically.
function replay() {
  let pivots=0, terminalMultipliers=0, decayRegimes={gaussian:0,power:0};
  for (const k of [4096,8192,16384]) {
    const m=64*k*k;
    for (const n of [2*k,3*k,5*k]) {
      const beta=rational(n-k,n);
      const a=j=>rational(n*j,k*(n-k+j));
      for (const j of [k,3*k/4,k/2]) {
        for (const d of [768,1024,k/8,k/4]) {
          if (d>j/2 || beta.times(rational(d)).compareReal(rational(512))<0) continue;
          const tests=[];
          if (j===k) {
            for (const length of [rational(1,k*k),rational(1,k),rational(d,k),rational(1,4)]) {
              // The directions (3 ± 4i)/5 have modulus exactly one.
              for (const sign of [1,-1]) tests.push([one.minus(length.times(new Gaussian(3,4*sign,5))),length]);
            }
          }
          for (const u of [rational(-1,2),rational(1,3),one.minus(rational(1,k*k))]) {
            tests.push([u,one.minus(a(j).times(u))]);
          }
          for (const [u,absX] of tests) {
            const x=one.minus(a(j).times(u));
            check(x.normSquared().equals(absX.times(absX)),"chosen terminal modulus");
            const H=rational(k).times(absX).plus(rational(d));
            const gamma=a(j).times(u).over(rational(j)).minus(rational(1,m)).over(x);
            const T=one.over(one.plus(gamma.times(rational(d))));
            const bound=rational(13*d).over(H);
            check(gamma.times(T).times(rational(d)).normSquared().compareReal(bound.times(bound))<=0,
                  "terminal multiplier");
            terminalMultipliers++;
            const last=Math.floor(j/2);
            for(const h of new Set([1,2,7,Math.floor(last/4),Math.floor(last/2),last-1,last])) {
              const ell=j-h;
              if(ell===d)continue;
              const xEll=one.minus(a(ell).times(u));
              const shift=rational((m-ell)*d,m*(ell-d));
              const inverseGain=xEll.plus(shift).normSquared().over(xEll.normSquared()).minus(one);
              const side=H.plus(rational(h));
              const lower=beta.times(rational(d*h)).over(rational(16).times(side).times(side));
              check(inverseGain.compareReal(lower)>=0,"one-stage inverse squared gain");
              pivots++;
              const regime=rational(h).compareReal(H)<=0?"gaussian":"power";
              decayRegimes[regime]++;
            }
          }
        }
      }
    }
  }
  return {pivots,terminalMultipliers,decayRegimes};
}

console.log(JSON.stringify(replay(),null,2));
