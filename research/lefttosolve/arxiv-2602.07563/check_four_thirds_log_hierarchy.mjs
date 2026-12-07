// Run with: node check_four_thirds_log_hierarchy.mjs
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

function at(a,i) {return i>=0 && i<a.length ? a[i] : zero;}
function fact(n) {let a=1n;for(let j=2n;j<=BigInt(n);j++)a*=j;return a;}
function choose(n,d) {return fact(n)/(fact(d)*fact(n-d));}
function logarithm(f,degree) {
  check(at(f,0).equals(one),"unit formal constant");
  const l=Array(degree+1).fill(zero);
  for(let d=1;d<=degree;d++) {
    let v=at(f,d);
    for(let a=1;a<d;a++) v=v.minus(rational(a,d).times(l[a]).times(at(f,d-a)));
    l[d]=v;
  }
  return l;
}
function nonlinear(x,degree) {
  const f=x.slice();f[0]=one;
  const l=logarithm(f,degree);
  return l.map((v,i)=>i===0?zero:at(x,i).minus(v));
}
function checkBoard(k,m,n,u,counts) {
  let prev=[one],previousPhi=[one],reference=one,finalLog;
  for(let j=1;j<=k;j++) {
    const a=rational(n*j,k*(n-k+j)),x=one.minus(a.times(u));
    const gamma=a.times(u).over(rational(j)).minus(rational(1,m)).over(x),eta=one.over(rational(m).times(x));
    const row=[one],phi=[one],oldLog=logarithm(previousPhi,j);
    for(let d=1;d<=j;d++) {
      const pivot=one.plus(rational(d).times(gamma)),T=one.over(pivot),A=rational(j-d,j).times(T);
      row[d]=rational(j-d,j).times(at(prev,d)).plus(rational(d).times(eta).times(row[d-1])).over(pivot);
      phi[d]=row[d].times(rational(BigInt(m)**BigInt(d),fact(d)));
      check(T.normSquared().compareReal(rational(9))<=0,"physical T bound");
      const ab=one.minus(rational(d,3*j));
      check(A.normSquared().compareReal(ab.times(ab))<=0,"physical A contraction");
      const G=rational((j-d)*m,d*(m-j)).times(x);
      check(rational(d).times(gamma).times(G).normSquared().compareReal(rational(4))<=0,"gamma G bound");
      if(j>d) {
        const olda=rational(n*(j-1),k*(n-k+j-1));
        const oldG=rational((j-1-d)*m,d*(m-j+1)).times(one.minus(olda.times(u)));
        const B=oldG.over(one.plus(G)),bb=one.minus(rational(d,4*j));
        check(B.normSquared().compareReal(bb.times(bb))<=0,"degree-preserving B contraction");
        if(d>=2) {
          check(one.plus(G).normSquared().minus(oldG.normSquared()).compareReal(rational(2,3))>0,"energy difference of squares");
          counts.energyComparisons++;
        }
      }
      counts.physicalPivotComparisons++;
    }
    const l=logarithm(phi,j),X=Array(j+1).fill(zero),Y=Array(j+1).fill(zero);
    for(let d=1;d<=j;d++) {
      X[d]=rational(d).times(gamma).times(l[d]);
      if(d===1) X[d]=X[d].minus(rational(m).times(eta));
      Y[d]=rational(-d,j).times(oldLog[d]);
    }
    const NX=nonlinear(X,j),NY=nonlinear(Y,j);
    for(let d=1;d<=j;d++) {
      const lhs=one.plus(rational(d).times(gamma)).times(l[d]);
      let rhs=rational(j-d,j).times(oldLog[d]).plus(NX[d]).minus(NY[d]);
      if(d===1) rhs=rhs.plus(rational(m).times(eta));
      check(lhs.equals(rhs),"finite logarithmic hierarchy");
      if(d===j && j>1) counts.topDegreeCancellations++;
      counts.logCoefficientIdentities++;
    }
    reference=reference.times(rational(m-j,m).over(x));
    prev=row;previousPhi=phi;finalLog=l;
  }
  const activities=finalLog.map((x,d)=>d===0?zero:x.times(rational(fact(d),BigInt(m)**BigInt(d))));
  const Z=[one];
  for(let size=1;size<=k;size++) {
    let v=Z[size-1];
    for(let d=1;d<=size;d++) v=v.plus(rational(choose(size-1,d-1)).times(activities[d]).times(Z[size-d]));
    Z[size]=v;
  }
  let endpoint=zero;
  for(let d=0;d<=k;d++) endpoint=endpoint.plus(rational(choose(k,d)).times(prev[d]));
  check(Z[k].equals(endpoint),"full unconditioned labelled partition identity");
  check(reference.times(endpoint).equals(backward(k,m,n,u)),"physical backward bridge");
  counts.partitionIdentities++;counts.physicalBridges++;
}
function replay() {
  const counts={boards:0,evaluations:0,physicalPivotComparisons:0,energyComparisons:0,
    logCoefficientIdentities:0,topDegreeCancellations:0,partitionIdentities:0,physicalBridges:0};
  const points=[zero,rational(-1),new Gaussian(0,1),new Gaussian(3,4,5),new Gaussian(99,1,100)];
  for(const k of [2,3,5])for(const m of [30*k,100*k])for(const n of [k+1,2*k,12*k]){
    counts.boards++;
    for(const u of points){checkBoard(k,m,n,u,counts);counts.evaluations++;}
  }
  return counts;
}
console.log(JSON.stringify(replay(),null,2));
