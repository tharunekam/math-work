'use strict';

// Outward-rounded positive mantissas keep every factorial inside an exact
// interval, up to a common dyadic shift at each step.
function walkOddFactorials(upperOrder, visit) {
  if (!Number.isSafeInteger(upperOrder) || upperOrder < 3 || upperOrder > 15000001) {
    throw Error('Invalid final factorial order');
  }
  const bits = 112;
  const one = 1n << BigInt(bits);
  const drop = BigInt(bits - 61);
  const coarseUnit = 1n << drop;
  let low = one;
  let high = one;
  for (let order = 1; order <= upperOrder; ++order) {
    low *= BigInt(order);
    high *= BigInt(order);
    const shift = BigInt(low.toString(2).length - 1 - bits);
    const den = 1n << shift;
    low >>= shift;
    high = (high + den - 1n) >> shift;
    if (order < 3 || order % 2 === 0) continue;
    const key = low >> drop;
    if (low < one || low >= 2n * one || high > (key + 2n) * coarseUnit) {
      throw Error('Invalid outward enclosure at factorial ' + order);
    }
    visit(order, key);
  }
}

function sortedKeys(upperOrder) {
  const keys = new BigUint64Array(Math.floor((upperOrder - 1) / 2));
  let used = 0;
  walkOddFactorials(upperOrder, (_, key) => { keys[used++] = key; });
  if (used !== keys.length) throw Error('Factorial count');
  keys.sort();
  return keys;
}

function separateFactorials(upperOrder) {
  if (upperOrder < 5) throw Error('At least two factorials are required');
  const keys = sortedKeys(upperOrder);
  const used = keys.length;
  const bits = 112;
  const one = 1n << BigInt(bits);
  let innerGap = 2n * one;
  for (let i = 1; i < keys.length; ++i) {
    const gap = keys[i] - keys[i-1];
    if (gap < innerGap) innerGap = gap;
  }
  const wrapGap = 2n * keys[0] - keys[used - 1];
  if (innerGap <= 2n || wrapGap <= 2n) throw Error('Insufficient separation');
  return {upper_order:upperOrder, odd_factorials:used, fraction_bits:bits,
    grid_bits:61, enclosure_width:2, smallest_key:String(keys[0]),
    largest_key:String(keys[used-1]), minimum_adjacent_gap:String(innerGap), wrap_gap:String(wrapGap)};
}

module.exports = {walkOddFactorials, sortedKeys, separateFactorials};

if (require.main === module) {
  console.log(JSON.stringify(separateFactorials(Number(process.argv[2] || 13333335))));
}
