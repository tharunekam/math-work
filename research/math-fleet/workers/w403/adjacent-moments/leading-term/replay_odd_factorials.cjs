'use strict';

// Independent lower-only enclosure, advancing from one odd factorial to the
// next by the product of the two new factors. Keep 144 fraction bits.
function replaySeparation(last) {
  if (!Number.isSafeInteger(last) || last < 5 || last > 15000001 || last % 2 !== 1) {
    throw Error('Expected an odd last order from 5 to 15000001');
  }
  const bits = 144n;
  const scale = 1n << bits;
  const drop = bits - 61n;
  const keys = new BigUint64Array((last - 1) / 2);
  let head = scale;
  let exact = 1n;
  let exponent = 0;
  let used = 0;
  for (let i = 3; i <= last; i += 2) {
    const factor = BigInt(i - 1) * BigInt(i);
    head *= factor;
    const shift = head.toString(2).length - 145;
    if (shift < 0) throw Error('Negative shift');
    head >>= BigInt(shift);
    exponent += shift;
    const key = head >> drop;
    // Each downward rounding incurs a relative factor of at most 1+1/scale.
    // For j=(i-1)/2 steps, (1+1/scale)^j <= 1/(1-j/scale).
    const j = BigInt((i - 1) / 2);
    if ((head * scale) > (((key + 2n) << drop) * (scale - j))) {
      throw Error('Enclosure width at order ' + i);
    }
    if (i <= 4001) {
      exact *= factor;
      // Compare to the untruncated factorial, aligned on the same binary scale.
      const trueScaled = exact << bits;
      if ((key << (drop + BigInt(exponent))) > trueScaled ||
          ((key + 2n) << (drop + BigInt(exponent))) < trueScaled) {
        throw Error('Exact factorial check at order ' + i);
      }
    }
    keys[used++] = key;
  }
  keys.sort();
  let gap = keys[1] - keys[0];
  let nearestLow = keys[0];
  for (let i = 2; i < used; ++i) {
    const distance = keys[i] - keys[i - 1];
    if (distance < gap) {
      gap = distance;
      nearestLow = keys[i - 1];
    }
  }
  const wrap = 2n * keys[0] - keys[used - 1];
  const separation = (gap < wrap ? gap : wrap) - 2n;
  if (separation <= 0) throw Error('Intervals overlap');
  let threshold = 1;
  while (separation * ((1n << BigInt(threshold)) - 1n) <= (2n << 61n) + 2n) {
    ++threshold;
  }
  return {upper_order:last, odd_factorials:used, fraction_bits:144,
    grid_bits:61, enclosure_width:2, smallest_key:String(keys[0]),
    largest_key:String(keys[used - 1]), minimum_adjacent_gap:String(gap),
    nearest_lower_key:String(nearestLow), wrap_gap:String(wrap),
    sufficient_minimum_exponent:threshold, direct_exact_factorials:Math.min(used, 2000)};
}

module.exports = {replaySeparation};

if (require.main === module) {
  console.log(JSON.stringify(replaySeparation(Number(process.argv[2] || 13333335))));
}
