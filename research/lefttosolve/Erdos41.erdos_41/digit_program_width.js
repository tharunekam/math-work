"use strict";

// A prefix specifies the bits in mask. Its residual is the set of assignments
// on the complementary bits completing the prefix to an accepted integer.
function digitPrograms(row, bits) {
  if (!Number.isInteger(bits) || bits < 1 || bits > 18) {
    throw Error("bits must be between 1 and 18");
  }
  const count = 2 ** bits;
  const full = count - 1;
  if (!Array.isArray(row) || new Set(row).size !== row.length ||
      row.some(x => !Number.isInteger(x) || x < 0 || x >= count)) {
    throw Error("row must contain distinct nonnegative integers below 2^bits");
  }
  const width = new Uint32Array(count);
  const peak = new Uint32Array(count);
  const total = new Uint32Array(count);
  const peakLast = new Uint8Array(count);
  const totalLast = new Uint8Array(count);

  for (let mask = 0; mask < count; mask++) {
    const groups = new Map();
    for (const x of row) {
      const prefix = x & mask;
      if (!groups.has(prefix)) groups.set(prefix, []);
      groups.get(prefix).push(x & (full ^ mask));
    }
    let used = 0;
    for (let x = mask; x; x &= x - 1) used++;
    const signatures = new Set([...groups.values()].map(
      values => values.sort((a, b) => a - b).join(",")
    ));
    if (groups.size < 2 ** used) signatures.add("");
    width[mask] = signatures.size;

    if (!mask) {
      peak[mask] = total[mask] = width[mask];
      continue;
    }
    peak[mask] = total[mask] = 0xFFFFFFFF;
    for (let bit = 0; bit < bits; bit++) {
      if (!(mask & (1 << bit))) continue;
      const before = mask ^ (1 << bit);
      const newPeak = Math.max(peak[before], width[mask]);
      const newTotal = total[before] + width[mask];
      if (newPeak < peak[mask]) {
        peak[mask] = newPeak;
        peakLast[mask] = bit;
      }
      if (newTotal < total[mask]) {
        total[mask] = newTotal;
        totalLast[mask] = bit;
      }
    }
  }

  function reconstruct(last) {
    const order = [];
    for (let mask = full; mask;) {
      const bit = last[mask];
      order.push(bit);
      mask ^= 1 << bit;
    }
    order.reverse();
    let mask = 0;
    const layers = [width[0]];
    for (const bit of order) {
      mask |= 1 << bit;
      layers.push(width[mask]);
    }
    return {read_order_bit_positions_lsb_zero: order, layer_widths: layers};
  }

  return {row, bits, subsets: count, minimum_maximum_width: peak[full],
          minimum_total_layer_width: total[full],
          peak_optimal_witness: reconstruct(peakLast),
          size_optimal_witness: reconstruct(totalLast)};
}

// Independently materialize all 16 truth values in each of all 24 bit orders.
function validateDigitDP() {
  const bits = 4;
  const domain = 1 << bits;
  const orders = [];
  function permute(prefix) {
    if (prefix.length === bits) {
      orders.push(prefix);
      return;
    }
    for (let bit = 0; bit < bits; bit++) {
      if (!prefix.includes(bit)) permute(prefix.concat(bit));
    }
  }
  permute([]);
  let tested = 0;
  for (let mask = 0; mask < 2 ** domain; mask++) {
    const row = [];
    const sums = new Set();
    let sidon = true;
    for (let i = 0; i < domain && sidon; i++) {
      if (!(mask & (1 << i))) continue;
      row.push(i);
      for (const j of row) {
        if (sums.has(i + j)) { sidon = false; break; }
        sums.add(i + j);
      }
    }
    if (!sidon) continue;
    tested++;
    const result = digitPrograms(row, bits);
    let minPeak = Infinity, minTotal = Infinity;
    for (const order of orders) {
      const truth = [];
      for (let word = 0; word < domain; word++) {
        let value = 0;
        for (let i = 0; i < bits; i++) {
          value |= ((word >>> (bits - 1 - i)) & 1) << order[i];
        }
        truth.push((mask >>> value) & 1);
      }
      const widths = [];
      for (let i = 0; i <= bits; i++) {
        const size = domain >>> i;
        const signatures = new Set();
        for (let start = 0; start < domain; start += size) {
          signatures.add(truth.slice(start, start + size).join(""));
        }
        widths.push(signatures.size);
      }
      minPeak = Math.min(minPeak, Math.max(...widths));
      minTotal = Math.min(minTotal, widths.reduce((a, b) => a + b));
    }
    if (result.minimum_maximum_width !== minPeak ||
        result.minimum_total_layer_width !== minTotal) {
      throw Error("dynamic programming mismatch at subset " + mask);
    }
  }
  return {all_masks: 2 ** domain, Sidon_subsets: tested,
          all_orders_per_subset: orders.length,
          checks: "independent truth-table enumeration for every 4-bit Sidon subset"};
}

if (typeof require !== "undefined" && require.main === module) {
  const args = process.argv.slice(2);
  const output = args[0] === "validate" ? validateDigitDP() :
    digitPrograms(JSON.parse(args[1]), Number(args[0]));
  console.log(JSON.stringify(output, null, 2));
}
