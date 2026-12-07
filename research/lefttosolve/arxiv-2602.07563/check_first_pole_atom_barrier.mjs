// Run with: node check_first_pole_atom_barrier.mjs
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

function factorial(n) {
  let product = 1n;
  for (let i = 2n; i <= BigInt(n); i++) product *= i;
  return product;
}

function binomial(n, d) { return factorial(n) / (factorial(d) * factorial(n-d)); }
function atom(k) { return rational(factorial(k), BigInt(k)**BigInt(k)); }
function scale(k,m,n,i,d) { return rational(m*n*(i-d), k*(n-k+i)*(m-d)); }

// Work backward in physical rows. At a departure out of the last row the
// continuation is 1. No division by an uncanceled pole is made at delta = 0.
function backward(k, m, n, delta) {
  check(!delta.equals(zero), "use the regular formula at delta=0");
  const u = one.minus(delta);
  let nextRow = Array(k+1).fill(one);
  for (let i = k; i >= 1; i--) {
    const row = Array(i+1);
    for (let d = i; d >= 0; d--) {
      let continuation = rational(m-i,m-d).times(nextRow[d]);
      if (d < i) continuation = continuation.plus(rational(i-d,m-d).times(row[d+1]));
      row[d] = continuation.over(one.minus(u.times(scale(k,m,n,i,d))));
    }
    nextRow = row;
  }
  let complement = nextRow[0];
  for (let i = 1; i <= k; i++) {
    complement = complement.times(one.minus(u.times(scale(k,m,n,i,0))));
  }
  for (let d = 1; d < k; d++) {
    complement = complement.times(one.minus(u.times(scale(k,m,n,k,d))));
  }
  return complement;
}

function normalized(k, m, n, delta) {
  const u = one.minus(delta);
  let previous = [one], common = one;
  for (let i = 1; i <= k; i++) {
    const x = one.minus(u.times(scale(k,m,n,i,0)));
    const row = [one];
    for (let d = 1; d <= i; d++) {
      const pivot = rational(i-d,i).times(x).plus(rational(d*(m-i),i*m));
      const incoming = d === i ? zero : x.times(previous[d]);
      const value = incoming.plus(rational(i-d+1,m).times(row[d-1])).over(pivot);
      const majorant = rational(binomial(i,d) * BigInt(i)**BigInt(d), BigInt(m-i)**BigInt(d));
      check(value.compareReal(zero) >= 0 && value.compareReal(majorant) <= 0, "row majorant");
      row.push(value);
    }
    common = common.times(rational(m-i,m));
    previous = row;
  }
  for (let d = 1; d < k; d++) common = common.times(one.minus(u.times(scale(k,m,n,k,d))));
  return common.times(previous.reduce((a,b) => a.plus(b), zero));
}


// Independent reference-normalized recurrence in FIRST_POLE_COMPLEMENT_RECURRENCE.md.
// It cancels a unit/unit reference ratio before specializing the endpoint.
function normalizedPostHolding(k,m,n,delta) {
  const u = one.minus(delta);
  const b = d => d === k ? zero : scale(k,m,n,k,d);
  function ratio(ref,a) {
    if (a.equals(one)) {
      check(ref.equals(one), "unit holding bound");
      return one;
    }
    return one.minus(ref.times(u)).over(one.minus(a.times(u)));
  }
  let previous = [one];
  for(let i=1;i<=k;i++) {
    const row=[];
    for(let d=0;d<=i;d++) {
      const a = d === i ? zero : scale(k,m,n,i,d);
      let sum = zero;
      if (d < i) {
        sum = rational(m-i+1,m-d).times(ratio(scale(k,m,n,i,0),a)).times(previous[d]);
      }
      if (d > 0) {
        const death = rational(i-d+1,m-d+1).times(ratio(b(d),a)).times(row[d-1]);
        sum = sum.plus(death);
      }
      row.push(sum);
    }
    previous=row;
  }
  let tail=one, total=zero;
  for(let d=k;d>=0;d--) {
    total=total.plus(rational(m-k,m-d).times(previous[d]).times(tail));
    if (d > 0) tail = tail.times(ratio(b(d),zero));
  }
  return total;
}
function ceilingAtTrillion(x) {
  check(x.im === 0n && x.re >= 0n, "positive real expected");
  return ((x.re*1000000000000n + x.den-1n) / x.den).toString();
}

function replayGrid() {
  const result = {boards:0, scaleGaps:0, normalizedReal:0, realAgreements:0,
                  fullDisk:0, rightHalfDisk:0};
  let worstReal = zero, worstComplexSquare = zero;
  const fullDirections = [[1,0,1],[-1,0,1],[0,1,1],[0,-1,1],[3,4,5],[-3,4,5]];
  const rightDirections = [[1,0,1],[0,1,1],[0,-1,1],[3,4,5]];
  for (let k = 2; k <= 7; k++) {
    const gaps = new Set([1,2,k,k*k-1,k*k,k*k+1,10*k*k]);
    for (const g of gaps) {
      for (const n of new Set([k,k+1,2*k,10*k])) {
        const m = k+g, p = atom(k);
        result.boards++;
        for (let i = 1; i <= k; i++) {
          for (let d = 0; d <= i; d++) {
            const a = scale(k,m,n,i,d);
            check(a.compareReal(zero) >= 0 && a.compareReal(one) <= 0, "scale range");
            if (a.compareReal(one) < 0) {
              check(one.minus(a).compareReal(rational(1,k*k)) >= 0, "scale gap");
              result.scaleGaps++;
            }
          }
        }
        for (const divisor of [0,5,3,2]) {
          const delta = divisor === 0 ? zero : rational(1,divisor*k*k);
          const value = normalized(k,m,n,delta);
          check(normalizedPostHolding(k,m,n,delta).equals(value), "real reference-normalized state");
          result.normalizedReal++;
          if (divisor === 0) {
            check(value.equals(p), "endpoint atom");
          } else {
            check(value.equals(backward(k,m,n,delta)), "backward/normalized mismatch");
            result.realAgreements++;
          }
          const ratio = value.over(p), bound = one.plus(rational(k*k).times(delta));
          check(ratio.compareReal(one) >= 0 && ratio.compareReal(bound.times(bound)) <= 0, "real bound");
          if (divisor === 3 && ratio.compareReal(worstReal) > 0) worstReal = ratio;
        }
        for (const [factor, directions, count] of [[5,fullDirections,"fullDisk"],
                                                    [4,rightDirections,"rightHalfDisk"]]) {
          for (const [a,b,den] of directions) {
            const delta = new Gaussian(a,b,den*factor*k*k);
            const ratio = backward(k,m,n,delta).over(p);
            check(normalizedPostHolding(k,m,n,delta).over(p).equals(ratio), "complex reference-normalized state");
            const errorSquare = ratio.minus(one).normSquared();
            check(errorSquare.compareReal(rational(49,81)) <= 0, "complex error");
            check(ratio.normSquared().compareReal(rational(4,81)) >= 0, "complex margin");
            if (errorSquare.compareReal(worstComplexSquare) > 0) worstComplexSquare = errorSquare;
            result[count]++;
          }
        }
      }
    }
  }
  result.realCeilingAtTrillion = ceilingAtTrillion(worstReal);
  result.squareErrorCeilingAtTrillion = ceilingAtTrillion(worstComplexSquare);
  return result;
}

// Four positive terms from the last three rows, taken at n=k, m=k+1,
// delta=2/k². The full transform computed in backward() uses none of these
// lower-bound formulas.
function fourTermBound(k) {
  check(k >= 4, "three terminal source indices required");
  const m = k+1, delta = rational(2,k*k);
  const t = (i,d) => delta.times(rational(m*(i-d), d*(m-i)));
  const r = i => rational((i-1)*(m-i),i*(m-i+1));
  let total = one, previousCumulative = zero, mass = rational(1,BigInt(k+1)**BigInt(k));
  let power = one, terminalPrefix = one, previousDenominator = one;
  for (let j = 1; j <= 3; j++) {
    previousCumulative = previousCumulative.plus(mass);
    const reach = one.minus(previousCumulative);
    mass = mass.times(rational(k*(k-j+1),j));
    power = power.times(r(k));
    previousDenominator = previousDenominator.times(one.plus(t(k-1,j)));
    const source = reach.times(t(k,j)).times(power);
    total = total.plus(source.times(terminalPrefix).over(previousDenominator));
    if (j === 1) {
      const extra = source.times(t(k-1,1)).times(r(k-1))
                    .over(previousDenominator.times(one.plus(t(k-2,1))));
      total = total.plus(extra);
    }
    terminalPrefix = terminalPrefix.times(one.plus(t(k,j)));
  }
  return total;
}

function replayBarrier() {
  const k = 21, delta = rational(2,k*k);
  const lower = fourTermBound(k);
  const expected = rational(2577887596001226331871627334782774609n,
                            1286814947499082459492163365444386816n);
  const actual = backward(k,k+1,k,delta).over(atom(k));
  check(lower.equals(expected) && lower.compareReal(rational(2)) > 0, "finite obstruction");
  check(actual.compareReal(lower) >= 0, "four-term lower bound exceeds the physical value");
  check(actual.compareReal(rational(2528131786683n,1000000000000n)) > 0 &&
        actual.compareReal(rational(2528131786684n,1000000000000n)) <= 0, "physical interval");
  return {rank:k, rows:k+1, columns:k, delta:"2/441",
          lowerNumerator:lower.re.toString(), lowerDenominator:lower.den.toString(),
          physicalRatioCeilingAtTrillion:ceilingAtTrillion(actual)};
}

console.log(JSON.stringify({grid:replayGrid(), barrier:replayBarrier()}, null, 2));
