"use strict";

function mixedPeriods() {
  function requireTrue(condition, message) {
    if (!condition) throw new Error(message);
  }
  function population(value) {
    return value.toString(2).split("1").length - 1;
  }
  function spread(value) {
    let sum = 0n;
    let place = 1n;
    while (value > 0n) {
      if (value & 1n) sum += place;
      value >>= 1n;
      place <<= 2n;
    }
    return sum;
  }
  function gcd(a, b) {
    if (a < 0n) a = -a;
    while (b !== 0n) [a,b] = [b,a % b];
    return a;
  }
  function mod(value, modulus) {
    return (value % modulus + modulus) % modulus;
  }
  function inverse(value, modulus) {
    let a = value, b = modulus, x = 1n, y = 0n;
    while (b !== 0n) {
      const quotient = a / b;
      [a,b] = [b,a % b];
      [x,y] = [y,x - quotient * y];
    }
    requireTrue(a === 1n, "noninvertible denominator");
    return mod(x, modulus);
  }
  function inspect(width, mask) {
    const base = 1n << BigInt(width);
    const baseSquared = base * base;
    const a = BigInt(mask), v = 3n*a % base, carry = 3n*a / base, c = v+carry;
    const n = population(a), p = population(c), correction = population(v)-p+Number(carry);
    requireTrue(c < base && carry <= 1n && correction >= 0, "bad block digits");
    let denominator = (base-1n) * (baseSquared-1n);
    let numerator = (spread(v)-spread(c))*denominator
          + (6n*spread(a)-spread(c))*(base-1n) - 3n*a*a*(base+1n);
    const divisor = gcd(numerator, denominator);
    numerator /= divisor;
    denominator /= divisor;
    const q = Number(denominator/gcd(denominator,baseSquared-1n));
    requireTrue(BigInt(q) === (base-1n)/gcd(base-1n,3n*a*a), "state denominator");
    requireTrue(2*(n-p) <= width-1, "cyclic carry bound");
    for (const copies of [1,2,3,5]) {
      const end = base ** BigInt(copies);
      const word = a*(end-1n)/(base-1n);
      const direct = spread(3n*word)-6n*spread(word)-3n*word*word;
      requireTrue(mod(direct*denominator-numerator,end) === 0n, "quadratic coefficient");
      requireTrue(population(3n*word) === copies*p+correction, "linear population");
    }
    const inv = inverse(denominator,base);
    const count = [0], states = [];
    let state = numerator;
    const pre = 6, period = 2*q;
    for (let j=0; j<pre+period; j++) {
      states.push(state);
      const digit = mod(state*inv,base);
      requireTrue((state-denominator*digit)%base===0n, "inexact state update");
      state = (state-denominator*digit)/base;
      count.push(count[j]+population(digit));
    }
    requireTrue(state === states[pre], "period failed");
    const cycleOnes = count[pre+period]-count[pre];
    requireTrue(cycleOnes >= width*(q-1), "equally spaced orbit bound");
    const gain = cycleOnes+(p-n)*period;
    requireTrue(gain>0, "nonpositive count surplus per period");
    let lastDeficit = 0, worst = 0;
    for (let copies=0; copies<pre+period; copies++) {
      const surplus = (p-n)*copies+correction+count[copies];
      worst = Math.min(worst,surplus);
      if (surplus >= 3*width) continue;
      const extra = copies<pre ? 0 : Math.floor((3*width-1-surplus)/gain);
      lastDeficit = Math.max(lastDeficit,copies+extra*period);
    }
    return {mask,n,p,q,period,cycleOnes,gain,lastDeficit,worst,
            numerator:numerator.toString(),denominator:denominator.toString()};
  }
  const byWidth = [], selected = [];
  let total = 0, largestCardinality = 0;
  for (let width=4;width<=13;width++) {
    let masks = 0, largestPeriod = 0, lastDeficitCardinality = 0, witness = null;
    for (let mask=1;mask<2**(width-1);mask+=2) {
      if (!(mask & (mask>>1)) || population(BigInt(mask))%2===0) continue;
      const row = inspect(width,mask);
      masks++;
      largestPeriod = Math.max(largestPeriod,row.period);
      if (row.n*row.lastDeficit > lastDeficitCardinality) {
        lastDeficitCardinality = row.n*row.lastDeficit;
        witness = mask;
      }
      if (width===7 && (mask===59 || mask===55)) selected.push(row);
    }
    total += masks;
    largestCardinality = Math.max(lastDeficitCardinality,largestCardinality);
    byWidth.push({width,masks,largestPeriod,lastDeficitCardinality,witness});
  }
  requireTrue(total===1860 && largestCardinality===917,"unexpected census");
  return {eligibleMasks:total,checkedFiniteWords:4*total,largestCardinality,
          lastDeficitIncludesEvenRepetitions:true,byWidth,alternatingRuns:selected};
}

console.log(JSON.stringify(mixedPeriods(),null,2));
