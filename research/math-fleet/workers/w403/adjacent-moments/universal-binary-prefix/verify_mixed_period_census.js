"use strict";

function prefixCensus() {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  function bitCount(value) {
    return value.toString(2).split("1").length - 1;
  }
  function scatter(value) {
    let result = 0n, place = 1n;
    while (value > 0n) {
      if (value & 1n) result += place;
      value >>= 1n;
      place <<= 2n;
    }
    return result;
  }
  function mod(value, modulus) {
    return (value % modulus + modulus) % modulus;
  }
  function gcd(a, b) {
    if (a < 0n) a = -a;
    while (b) [a,b] = [b,a % b];
    return a;
  }
  function invert(a, b) {
    let old = a, next = b, x = 1n, y = 0n;
    while (next) {
      const quotient = old / next;
      [old,next] = [next,old % next];
      [x,y] = [y,x - quotient*y];
    }
    check(old===1n, "denominator not invertible");
    return mod(x,b);
  }
  // Sum floor((slope*i+offset)/denominator) for 0 <= i < count.
  function floorSum(count, denominator, slope, offset) {
    let answer = 0n;
    while (true) {
      answer += count*(count-1n)/2n*(slope/denominator) + count*(offset/denominator);
      slope %= denominator;
      offset %= denominator;
      const top = slope*count+offset;
      if (top < denominator) return answer;
      count = top/denominator;
      offset = top%denominator;
      [denominator,slope] = [slope,denominator];
    }
  }
  function exactSurplus(data, copies) {
    const {width,base,baseSquared,n,p,correction,period,denominator,state,initialOnes,cycleOnes} = data;
    const after = copies-6;
    const pairs = Math.floor(after/2);
    const remainder = BigInt(pairs%period);
    let ones = initialOnes + Math.floor(pairs/period)*cycleOnes;
    if (denominator===1n) {
      ones += (after%2)*Number(state<0n)*width;
    } else {
      const origin = -state;
      const step = mod((1n-baseSquared)*origin,denominator);
      let slope = step, offset = origin+step;
      let previous = floorSum(remainder,denominator,slope,offset);
      for (let i=1; i<=2*width; i++) {
        slope *= 2n;
        offset *= 2n;
        const current = floorSum(remainder,denominator,slope,offset);
        const bitOnes = current-2n*previous;
        check(bitOnes>=0n && bitOnes<=remainder, "invalid floor-sum bit count");
        ones += Number(bitOnes);
        previous = current;
      }
      if (after%2) {
        const point = mod(origin+(remainder+1n)*step,denominator);
        ones += bitCount((baseSquared*point/denominator)%base);
      }
    }
    return ones+(p-n)*copies+correction;
  }
  // Minimum of twice the sum of (population-difference) for h distinct
  // width-bit words, over minimumTerms <= h < period.
  function segmentBound(width, difference, period, minimumTerms) {
    let used = 0, loss = 0, binomial = 1;
    for (let weight=0; weight<=width; weight++) {
      let take = Math.min(binomial,period-1-used);
      if (weight>=difference) take = Math.min(take,Math.max(0,minimumTerms-used));
      used += take;
      loss += take*(weight-difference);
      binomial = binomial*(width-weight)/(weight+1);
      check(Number.isSafeInteger(binomial), "inexact binomial coefficient");
    }
    return 2*loss;
  }
  function inspect(width, mask) {
    const base = 1n << BigInt(width), baseSquared = base*base, a = BigInt(mask);
    const v = 3n*a%base, carry = 3n*a/base, c = v+carry;
    const n = bitCount(a), p = bitCount(c), difference = n-p;
    const correction = bitCount(v)-p+Number(carry);
    check(c<base && carry<=1n && correction>=0, "invalid period digits");
    let denominator = (base-1n)*(baseSquared-1n);
    let numerator = (scatter(v)-scatter(c))*denominator +
       (6n*scatter(a)-scatter(c))*(base-1n)-3n*a*a*(base+1n);
    const common = gcd(numerator,denominator);
    numerator /= common;
    denominator /= common;
    const period = Number(denominator/gcd(denominator,baseSquared-1n));
    check(BigInt(period)===(base-1n)/gcd(base-1n,3n*a*a), "wrong period denominator");
    const inverse = invert(denominator,base);
    let state = numerator, initialOnes = 0;
    for (let i=0;i<6;i++) {
      const digit = mod(state*inverse,base);
      initialOnes += bitCount(digit);
      state = (state-denominator*digit)/base;
    }
    const cycleNumerator = -BigInt(period)*(baseSquared-1n)*numerator;
    check(cycleNumerator%denominator===0n, "nonintegral residual word");
    const residual = mod(cycleNumerator/denominator,baseSquared-1n);
    let cycleOnes = width*(period-1)+bitCount(residual);
    if (denominator===1n) {
      check(state===0n || state===-1n, "integer state");
      cycleOnes = state===0n ? 0 : 2*width;
    } else {
      check(-denominator<state && state<0n,"fractional state");
    }
    const gain = cycleOnes-2*period*difference;
    check(gain>0,"nonpositive stationary gain");
    const data = {width,base,baseSquared,n,p,correction,period,denominator,state,initialOnes,cycleOnes};
    let directChecks = 0;
    if (width<=13) {
      let runningState=state, serialOnes=initialOnes;
      const checks=new Set([6,7,10,11,17,25,6+2*period,9+2*period]);
      for (let k=6; k<=9+2*period; k++) {
        if (checks.has(k)) {
          check(exactSurplus(data,k)===serialOnes-difference*k+correction,"direct prefix mismatch");
          directChecks++;
        }
        const digit=mod(runningState*inverse,base);
        serialOnes+=bitCount(digit);
        runningState=(runningState-denominator*digit)/base;
      }
    }
    const firstLarge = Math.floor(10000001/n)+1;
    const full = Math.floor((firstLarge-6)/(2*period));
    const tail = Math.floor((firstLarge-6)/2)%period;
    const initialSurplus = correction+initialOnes-6*difference;
    const lower = initialSurplus+full*gain +
      Math.min(segmentBound(width,difference,period,tail),
               gain+segmentBound(width,difference,period,0)) - Math.max(0,difference);
    check(Number.isSafeInteger(lower),"inexact lower bound");
    let checkpoints = 0;
    if (lower<3*width) {
      let copies=firstLarge;
      while (copies<firstLarge+2*period) {
        const surplus=exactSurplus(data,copies);
        check(surplus>=3*width, "uncovered repetition");
        checkpoints++;
        if (difference<=0) break;
        copies+=Math.floor((surplus-3*width)/difference)+1;
      }
    }
    return {checkpoints,directChecks};
  }
  let masks=0, fallbackMasks=0, exactCheckpoints=0, directChecks=0;
  const widths=[];
  for (let width=4; width<=21; width++) {
    let count=0, fallback=0, probes=0, maxProbes=0;
    for (let mask=1; mask<2**(width-1); mask+=2) {
      if (!(mask&(mask>>1)) || bitCount(BigInt(mask))%2===0) continue;
      const row=inspect(width,mask);
      count++;
      directChecks+=row.directChecks;
      if (row.checkpoints) fallback++;
      probes+=row.checkpoints;
      maxProbes=Math.max(maxProbes,row.checkpoints);
    }
    masks+=count;
    fallbackMasks+=fallback;
    exactCheckpoints+=probes;
    widths.push({width,masks:count,fallbackMasks:fallback,exactCheckpoints:probes,maxProbes});
  }
  check(masks===515432 && fallbackMasks===804 && exactCheckpoints===5917,"incomplete census");
  return {masks,fallbackMasks,exactCheckpoints,directChecks,widths};
}

console.log(JSON.stringify(prefixCensus(),null,2));
