// Run with: node check_survivor_log_transport.mjs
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


function at(a,i) { return i>=0 && i<a.length ? a[i] : zero; }
function evaluate(a,z) { let v=zero; for(let j=a.length-1;j>=0;j--) v=v.times(z).plus(a[j]);return v; }
function backward(k,m,n,u) {
  let future=null;
  for(let i=k;i>=1;i--) {
    const nu=rational(m-i), price=rational(m*n,k*(n-k+i));
    const row=[i===k ? one : future[1]];
    for(let q=1;q<=i;q++) {
      const continuation=i===k ? one : future[q+1];
      const numerator=nu.times(continuation).plus(rational(q).times(row[q-1]));
      row.push(numerator.over(nu.plus(rational(q)).minus(u.times(price).times(rational(q)))));
    }
    future=row;
  }
  return future[1];
}
function forward(k,m,n,u,counts) {
  let mass=[one];
  for(let j=1;j<=k;j++) {
    const nu=rational(m-j), price=rational(m*n,k*(n-k+j)), a=one.minus(u.times(price));
    if(m===j) {
      check(j===k,"infinite horizon must be last");
      const s=one.over(a);
      counts.infiniteEndpoints++;
      return s.times(evaluate(mass,s));
    }
    const hold=Array(j+2).fill(zero);
    for(let q=j;q>=1;q--) {
      hold[q]=at(mass,q-1).plus(rational(q+1).times(hold[q+1]))
                  .over(nu.plus(a.times(rational(q))));
    }
    const next=[hold[1]];
    for(let q=1;q<=j;q++) next.push(nu.times(hold[q]));
    for(let q=0;q<=j;q++) {
      const lhs=nu.plus(a.times(rational(q))).times(next[q])
                    .minus(rational(q+1).times(at(next,q+1)));
      const rhs=nu.times(at(mass,q-1));
      check(lhs.equals(rhs),"full survivor ODE coefficient");
      counts.coefficientIdentities++;
    }
    if(a.equals(zero)) counts.zeroStationaryPivots++;
    else {
      const s=one.over(a);
      check(evaluate(next,s).equals(s.times(evaluate(mass,s))),"stationary evaluation identity");
      counts.stationaryIdentities++;
    }
    counts.finiteRows++;
    mass=next;
  }
  counts.finiteEndpoints++;
  return evaluate(mass,one);
}
function arithmetic() {
  let checks=0;
  const lt=(a,b,label)=>{check(a.compareReal(b)<0,label);checks++;};
  lt(rational(81,112),one,"saturated absorption");
  lt(rational(45,31),rational(3,2),"saturated source");
  lt(rational(1,22),rational(1031,22272),"square seed root distance");
  lt(rational(35,32).times(rational(25,256)),rational(11,80),"square temporary norm");
  lt(rational(11,69).times(rational(35,29)),one,"square absorption");
  lt(rational(2,841),rational(1,256),"square center shift");
  lt(rational(35,32).over(one.minus(rational(35,32).times(rational(47,256)))),rational(2),"square source");
  const c=rational(1,100000), eps=rational(48).times(c), xmax=rational(77,10000);
  lt(rational(768).times(c).times(one.plus(eps)),xmax,"finite nonlinear norm");
  lt(eps.plus(one.plus(eps).times(xmax).over(one.minus(xmax))),rational(1,100),"retained dissipation");
  lt(one.over(one.minus(eps).times(one.minus(eps))),rational(2),"finite center shift");
  lt(one.plus(eps).over(one.minus(one.plus(eps).times(rational(96).times(c)))),rational(2),"finite source");
  lt(rational(100,99).times(rational(4,47).plus(rational(2))),rational(3),"finite harmonic majorant");
  lt(rational(1,256).plus(rational(1,24)),rational(1,20),"prefix attraction budget");
  lt(rational(1,2).plus(rational(1,128)).plus(rational(1,12)),rational(3,5),"prefix exponent");
  let term=one,sum=one;
  for(let j=1;j<=4;j++){term=term.times(rational(3,5*j));sum=sum.plus(term);}
  const fifth=term.times(rational(3,25));
  lt(sum.plus(fifth.over(one.minus(rational(1,10)))),rational(2),"prefix exponential bound");
  return checks;
}
function replay() {
  const counts={boards:0,evaluations:0,finiteRows:0,coefficientIdentities:0,
    stationaryIdentities:0,zeroStationaryPivots:0,finiteEndpoints:0,infiniteEndpoints:0};
  const points=[zero,rational(1,1024),rational(-1,3),rational(1,3),
    new Gaussian(0,1,2),new Gaussian(3,4,5)];
  for(let k=1;k<=7;k++) for(const m of new Set([k,k+1,2*k]))
    for(const n of new Set([k,k+1,2*k,5*k])) {
      counts.boards++;
      for(const u of points) {
        check(forward(k,m,n,u,counts).equals(backward(k,m,n,u)),"physical terminal transform");
        counts.evaluations++;
      }
    }
  counts.exactArithmeticChecks=arithmetic();
  return counts;
}
console.log(JSON.stringify(replay(),null,2));
