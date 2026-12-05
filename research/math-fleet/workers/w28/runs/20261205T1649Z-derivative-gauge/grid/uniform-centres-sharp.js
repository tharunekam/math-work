// Histogram mass uses 2^62 units in two unsigned base-2^31 limbs.
// Reported bounds use 2^50 units, rounded outward at interval extraction.
function primeTest(p) {
  for (let q = 2; q*q <= p; ++q) if (p % q === 0) return false;
  return p >= 2;
}
function cutoff(k,num,den) {
  const target = 1n << BigInt(num*k);
  let lo = 1, hi = 2**Math.ceil(num*k/den);
  while (lo < hi) {
    const mid = Math.ceil((lo+hi)/2);
    if (BigInt(mid)**BigInt(den) <= target) lo = mid;
    else hi = mid-1;
  }
  return lo;
}
function enclosure(bits,cellBits,first,last,num,den,radius = 4) {
  if (![bits,cellBits,first,last,num,den,radius].every(Number.isInteger) ||
      !(6 <= first && first <= last && last <= cellBits && cellBits <= bits && bits <= 25 && 0 < num && num < den && 1 <= radius && radius <= 64))
    throw Error("invalid scale or exponent");
  const N = 2**bits, step = 2**(bits-cellBits), M = 2**50, guard = 9;
  const sink = Math.floor(N/2), start = 5*N/8, stop = 7*N/8;
  if (start-radius*N/2**first-guard < sink || stop+radius*N/2**first+guard > N)
    throw Error("a window reaches outside the grid");
  const radix = 2**31, len = N-sink+1;
  const high = new Uint32Array(len), low = new Uint32Array(len);
  const prefixHigh = new Uint32Array(len+1), prefixLow = new Uint32Array(len+1);
  const cells = (stop-start)/step;
  const maxLower = new Float64Array(cells), minUpper = new Float64Array(cells).fill(Infinity);
  high[N-sink] = 2**31;
  const marks = Array(17).fill(0n);
  marks[0] = 1n;
  let next = 2, count = 0, product = 1n;
  const rows = [];
  for (let k = first; k <= last; ++k) {
    const P = cutoff(k,num,den);
    for (; next <= P; ++next) {
      const p = next;
      if (!primeTest(p)) continue;
      if (p > 2**20) throw Error('prime exceeds the exact two-limb division range');
      ++count;
      const pb = BigInt(p);
      product *= pb;
      for (let j = 16; j >= 0; --j) marks[j] = (pb-1n)*marks[j] + (j ? marks[j-1] : 0n);
      for (let i = sink; i <= N; ++i) {
        const k0 = i-sink, a = high[k0], b = low[k0];
        if (!a && b < p) continue;
        const ah = Math.floor(a/p);
        const bl = Math.floor(((a-ah*p)*radix+b)/p);
        const j = i - Math.floor((i+Math.floor(p/2))/p);
        if (j === i) continue;
        const diff = b-bl, borrow = diff < 0 ? 1 : 0;
        high[k0] = a-ah-borrow;
        low[k0] = diff+borrow*radix;
        if (j >= sink) {
          const dest = j-sink, sum = low[dest]+bl, carry = sum >= radix ? 1 : 0;
          low[dest] = sum-carry*radix;
          high[dest] += ah+carry;
        }
      }
    }
    const excess = product - marks.reduce((a,b)=>a+b,0n);
    const tailUnits = Number((excess*BigInt(M) + product-1n)/product);
    const error = tailUnits + Math.ceil(count*(N+1)/4096);
    if (error >= M) throw Error("excessive error budget");
    for (let i = 0; i < len; ++i) {
      const sum=prefixLow[i]+low[i], carry=sum >= radix ? 1 : 0;
      prefixHigh[i+1]=prefixHigh[i]+high[i]+carry;
      prefixLow[i+1]=sum-carry*radix;
    }
    function mass(l,r) {
      if (l >= r) return 0;
      const left=l-sink, right=r-sink;
      return (prefixHigh[right]-prefixHigh[left])*(2**19)
        + Math.floor((prefixLow[right]-prefixLow[left])/4096);
    }
    const scale = 2**k, width = N/scale;
    const totals = [10,4,2].map(d=>({d,retained:0,runs:0,longest:0,streak:0}));
    for (let a = start, index = 0; a < stop; a += step, ++index) {
      const b = a+step;
      let largestInner = 0, smallestOuter = M;
      for (let j = -radius; j < radius; ++j) {
        largestInner = Math.max(largestInner,mass(b+j*width+guard,a+(j+1)*width-guard));
        smallestOuter = Math.min(smallestOuter,mass(a+j*width-guard,b+(j+1)*width+guard));
      }
      maxLower[index] = Math.max(maxLower[index],scale*(largestInner-error));
      minUpper[index] = Math.min(minUpper[index],scale*Math.min(M,smallestOuter+error+1));
      const lo = BigInt(maxLower[index]), hi = BigInt(minUpper[index]);
      for (const rec of totals) {
        const d = BigInt(rec.d);
        const keep = (d-1n)*lo <= (d+1n)*hi && 32n*d*hi >= (d-1n)*BigInt(M) && d*lo <= 32n*(d+1n)*BigInt(M);
        if (keep) {
          ++rec.retained;
          if (!rec.streak) ++rec.runs;
          rec.longest = Math.max(rec.longest,++rec.streak);
        } else rec.streak = 0;
      }
    }
    rows.push({k,P,prime_count:count,tail_units:tailUnits,absolute_error_units:error,cells,
      results:totals.map(({d,retained,runs,longest})=>({relative_error:"1/"+d,retained,runs,longest}))});
  }
  return {bits,cellBits,first,last,num,den,grid_units:'4611686018427387904',output_units:M,guard,radius,
    interval:["5/8","7/8"],slope:["1/32","32"],rows};
}

if (require.main === module) {
  const args=process.argv.slice(2).map(Number);
  if (args.length !== 7) throw Error('usage: node uniform-centres-sharp.js bits cellBits first last num den radius');
  console.log(JSON.stringify(enclosure(...args),null,2));
}
module.exports={enclosure};
