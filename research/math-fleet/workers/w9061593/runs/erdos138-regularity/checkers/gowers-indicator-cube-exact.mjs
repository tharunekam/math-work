// Exact integer replay of the indicator rounding in the all-order bridge.
function verify(prime, order) {
  const vertexCount = 2 ** order;
  const scale = 4n;
  const sampleCount = 2 ** prime;
  const coordinate = Array.from({length: prime}, (_, i) => BigInt(i % 5 - 2));
  let imbalance = coordinate.reduce((a, b) => a + b, 0n);
  for (let i = 0; imbalance !== 0n; ++i) {
    const j = i % prime;
    if (imbalance > 0n && coordinate[j] > -scale) {
      --coordinate[j];
      --imbalance;
    } else if (imbalance < 0n && coordinate[j] < scale) {
      ++coordinate[j];
      ++imbalance;
    }
  }

  // Each bit selects the negative sign at one true site. The Walsh transform
  // gives the exact moment of every parity mask under all sample weights.
  const moment = Array(sampleCount).fill(1n);
  for (let sample = 0; sample < sampleCount; ++sample) {
    for (let j = 0; j < prime; ++j) {
      moment[sample] *= scale + (sample & (1 << j) ? -coordinate[j] : coordinate[j]);
    }
  }
  const probabilityDenominator = (2n * scale) ** BigInt(prime);
  for (let step = 1; step < sampleCount; step *= 2) {
    for (let block = 0; block < sampleCount; block += 2 * step) {
      for (let j = block; j < block + step; ++j) {
        const left = moment[j], right = moment[j + step];
        moment[j] = left + right;
        moment[j + step] = left - right;
      }
    }
  }
  if (moment[0] !== probabilityDenominator) throw Error('Incorrect total probability');

  const histogram = new Int32Array(sampleCount);
  const valueDenominator = scale ** BigInt(vertexCount);
  let degenerate = 0, original = 0n, total = 0;
  for (let code = 0; code < prime ** order; ++code) {
    const shifts = [0];
    let remaining = code;
    for (let j = 0; j < order; ++j) {
      const increment = remaining % prime;
      remaining = Math.floor(remaining / prime);
      const known = shifts.length;
      for (let i = 0; i < known; ++i) shifts.push((shifts[i] + increment) % prime);
    }
    for (let x = 0; x < prime; ++x) {
      let used = 0, parity = 0, repeated = false, value = 1n;
      for (const shift of shifts) {
        const site = (x + shift) % prime;
        const bit = 1 << site;
        repeated ||= Boolean(used & bit);
        used |= bit;
        parity ^= bit;
        value *= coordinate[site];
      }
      if (repeated) ++degenerate;
      else if (moment[parity] * valueDenominator !== value * probabilityDenominator) {
        throw Error('The moment on distinct physical corners differs from the original product');
      }
      ++histogram[parity];
      original += value;
      ++total;
    }
  }
  if (2 * prime * degenerate > vertexCount * (vertexCount - 1) * total) {
    throw Error('Distinct-pair collision bound failed');
  }
  let expected = 0n;
  for (let mask = 0; mask < sampleCount; ++mask) {
    if (histogram[mask]) expected += BigInt(histogram[mask]) * moment[mask];
  }
  let difference = expected * valueDenominator - original * probabilityDenominator;
  if (difference < 0n) difference = -difference;
  if (difference > 2n * BigInt(degenerate) * probabilityDenominator * valueDenominator) {
    throw Error('Aggregate approximation exceeds the collision error');
  }
  return {p: prime, s: order, coordinates: coordinate.map(Number), samples: sampleCount,
    cubes: total, injective: total - degenerate, repeated: degenerate, distinct_mismatches: 0,
    original_cube_numerator: original.toString(),
    original_cube_denominator: (BigInt(total) * valueDenominator).toString(),
    rounded_expected_numerator: expected.toString(),
    rounded_expected_denominator: (BigInt(total) * probabilityDenominator).toString()};
}

const testCases = [[5, 2], [7, 3], [11, 3], [17, 4]];
console.log(JSON.stringify(testCases.map(([prime, order]) => verify(prime, order)), null, 2));
