// Run with: node check_uniform_marked_prefix_cluster.mjs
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

function power(value, n) {
  let out=one;
  for (let i=0; i<n; i++) out=out.times(value);
  return out;
}

function physicalMarked(m,w,u,x) {
  const p=w.length-1;
  let future=Array.from({length:p+1}, (_,d)=>power(x,p-d));
  for (let i=p; i>=1; i--) {
    const row=Array(i+1);
    for (let d=i; d>=0; d--) {
      let next=rational(m-i,m-d).times(future[d]);
      if (d<i) next=next.plus(rational(i-d,m-d).times(row[d+1]));
      const holding=w[i].times(rational(i-d,m-d));
      row[d]=next.over(one.minus(u.times(holding)));
    }
    future=row;
  }
  return future[0];
}

// Exact evaluation after integrating all intra-stage endpoint positions.
// A label can survive or select exactly one death endpoint.
function endpointSum(m,w,u,x) {
  const p=w.length-1, deaths=Array(p+1).fill(0), z=[], c=[];
  let prefactor=power(x,p), total=zero, configurations=0;
  for (let i=1; i<=p; i++) {
    const a=one.minus(u.times(w[i]));
    const t=rational(m-i).plus(rational(i).times(a));
    c[i]=zero.minus(a).over(t);
    z[i]=one.over(x.times(t));
    prefactor=prefactor.times(rational(m-i).over(t));
  }
  function visit(i, weight) {
    if (i<=p) {
      visit(i+1,weight);
      for (let j=i; j<=p; j++) {
        deaths[j]++;
        visit(i+1,weight.times(z[j]));
        deaths[j]--;
      }
      return;
    }
    configurations++;
    let prior=0;
    for (let j=1; j<=p; j++) {
      for (let h=0; h<=deaths[j]; h++) {
        weight=weight.over(one.plus(c[j].times(rational(prior+h))));
        if (h>0) weight=weight.times(rational(h));
      }
      prior+=deaths[j];
    }
    total=total.plus(weight);
  }
  visit(1,one);
  return {value:prefactor.times(total),configurations};
}

function replay() {
  let cases=0, comparisons=0, configurations=0, zeroPricePivots=0;
  const marks=[one,rational(2,3),new Gaussian(3,2,4),rational(-1,2)];
  const tilts=[zero,rational(1,512),new Gaussian(-1,1,1024)];
  for (let p=0; p<=5; p++) {
    for (const m of [48*p+1,1024]) {
      const indices=Array.from({length:p+1},(_,i)=>i);
      const k=Math.max(1,Math.floor(m/2)), n=3*k;
      const profiles=[
        indices.map(i=>i ? rational(m,i) : zero),
        indices.map(i=>rational(m*n,k*(n-k+i))),
        indices.map(i=>i%2===1 ? rational(Math.min(m,512),i) : zero)
      ];
      for (const w of profiles) {
        cases++;
        for (const u of tilts) for (const x of marks) {
          const result=endpointSum(m,w,u,x);
          check(result.value.equals(physicalMarked(m,w,u,x)),"exact endpoint / physical mismatch");
          check(!result.value.equals(zero),"marked transform vanished");
          if (w.slice(1).some(price=>u.times(price).equals(one))) zeroPricePivots++;
          comparisons++;
          configurations+=result.configurations;
        }
      }
    }
  }
  return {cases,comparisons,configurations,zeroPricePivots};
}

console.log(JSON.stringify(replay(),null,2));
