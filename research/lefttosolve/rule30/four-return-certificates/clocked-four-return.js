"use strict";

// A temporal word is stored least significant bit first. The zero initial
// A bit fixes one antiderivative of its western forcing. The initial B bit
// chooses between a word and its bitwise complement.
function search(rank, prefix = null) {
  if (!Number.isInteger(rank) || rank<0 || rank>17) {
    throw Error("Use an integer dyadic exponent from 0 through 17.");
  }
  const lag=2**rank;
  const ticks=3*lag;
  const masks=new Map();
  function mask(length) {
    if (!masks.has(length)) masks.set(length,(1n<<BigInt(length))-1n);
    return masks.get(length);
  }
  function inclusiveParity(bits,length) {
    const low=mask(length);
    bits &= low;
    for (let shift=1; shift<length; shift*=2) {
      bits = (bits ^ (bits<<BigInt(shift))) & low;
    }
    return bits;
  }
  function integrate(forcing,period) {
    const sums=inclusiveParity(forcing,period);
    const first=(sums<<1n)&mask(period);
    // Odd parity complements the second block; even parity repeats it.
    if ((sums>>BigInt(period-1))===0n) return [period,first];
    return [2*period,first | ((first^mask(period))<<BigInt(period))];
  }
  function firstTicks(bits,period) {
    for (let width=period; width<ticks+1; width*=2) bits |= bits<<BigInt(width);
    return bits&mask(ticks+1);
  }

  const observations=[lag,2*lag,3*lag];
  const tests=observations.reduce((bits,t)=>bits | (1n<<BigInt(t)),0n);
  // A zero temporal period denotes a finite trace through the last test.
  const stack=[{period:1,a:0n,b:1n,sites:1,word:1n}];
  const counts=[];
  let widestWord=1n, periodicVisits=0, truncatedVisits=0;
  while (stack.length) {
    const {period,a,b,sites,word}=stack.pop();
    if (sites>counts.length) {
      counts.push(0);
      widestWord=word;
    }
    counts[sites-1]++;
    let childPeriod, nextA, nextB;
    if (period!==0) {
      periodicVisits++;
      const [aPeriod,aBits]=integrate(a|b,period);
      if (aPeriod>lag && observations.some(t=>((aBits>>BigInt(t%aPeriod))&1n)!==0n)) continue;
      const westernB=(aPeriod===period) ? b : b|(b<<BigInt(period));
      const [bPeriod,bBits]=integrate((aBits>>1n)|westernB,aPeriod);
      childPeriod=bPeriod;
      nextA=(bPeriod===aPeriod) ? aBits : aBits|(aBits<<BigInt(aPeriod));
      nextB=bBits;
      if (bPeriod>lag) {
        nextA=firstTicks(nextA,bPeriod);
        nextB=firstTicks(nextB,bPeriod);
        childPeriod=0;
      }
    } else {
      truncatedVisits++;
      nextA=inclusiveParity((a|b)<<1n,ticks+1);
      if ((nextA&tests)!==0n) continue;
      nextB=inclusiveParity(nextA|(b<<1n),ticks+1);
      childPeriod=0;
    }
    const rightBit=1n<<BigInt(sites);
    const complementMask=mask(childPeriod||ticks+1);
    const fixed = prefix && sites<prefix.width;
    const chosen = fixed && (prefix.word & rightBit)!==0n;
    if (!fixed || !chosen) stack.push({period:childPeriod,a:nextA,b:nextB,sites:sites+1,word});
    if (!fixed || chosen) stack.push({period:childPeriod,a:nextA,b:nextB^complementMask,sites:sites+1,word:word|rightBit});
  }
  return {rank,lag,firstImpossibleWidth:counts.length+1,widestSurvivingWordHex:widestWord.toString(16),
    totalWords:periodicVisits+truncatedVisits,periodicVisits,truncatedVisits,exactWordCountsByWidth:counts};
}

function spatialVerify(result) {
  const mask=(1n << BigInt(result.firstImpossibleWidth-1))-1n;
  let a=0n,b=BigInt("0x"+result.widestSurvivingWordHex);
  if ((b&1n)!==1n || b>mask) throw Error("Invalid anchored word");
  for (let t=1;t<=3*result.lag;t++) {
    a=(a^((a|b)<<1n))&mask;
    b=(b^(a|(b<<1n)))&mask;
    if (t%result.lag===0 && a!==0n) throw Error("Spatial witness failed at tick "+t);
  }
}
module.exports={search,spatialVerify};
if (require.main===module) {
  const result=search(Number(process.argv[2]||16));
  spatialVerify(result);
  console.log(JSON.stringify(result,null,2));
}
