const chunkWidth = 65520;
const radix = 65536n;
const modulus = radix - 1n;
function wordOnes(width) {
  const words = Math.ceil(width / 16);
  return ((1n << BigInt(16 * words)) - 1n) / modulus;
}
const digits = [21845n, 13107n, 3855n, 255n];
const chunkMask = (1n << BigInt(chunkWidth)) - 1n;
const sharedMasks = digits.map(digit => digit * wordOnes(chunkWidth));
export function fieldRank(mask, masks = sharedMasks) {
  let value = mask;
  for (let i = 0; i < masks.length; i++) {
    value = (value & masks[i]) + ((value >> (1n << BigInt(i))) & masks[i]);
  }
  return Number(value % modulus);
}
export function boundedRank(mask, width) {
  if (mask < 0n || width < 0 || !Number.isInteger(width) || mask >> BigInt(width)) {
    throw new RangeError("mask must fit the stated nonnegative width");
  }
  let total = 0;
  while (width > chunkWidth) {
    total += fieldRank(mask & chunkMask);
    mask >>= BigInt(chunkWidth);
    width -= chunkWidth;
  }
  return total + fieldRank(mask);
}
export function variableRank(mask, width) {
  let sum = 0;
  const cap = chunkMask;
  while (width > 0) {
    const w = Math.min(chunkWidth, width);
    const piece = mask & cap;
    const ones = wordOnes(w);
    let v = piece;
    for (let i = 0; i < 4; i++) {
      const low = digits[i] * ones;
      const shift = 1n << BigInt(i);
      const high = low << shift;
      v = (v & low) + ((v & high) >> shift);
    }
    sum += Number(v % modulus);
    mask >>= BigInt(chunkWidth);
    width -= w;
  }
  return sum;
}
export function directRank(mask) {
  let count = 0;
  for (const digit of mask.toString(16)) {
    count += [0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(digit,16)];
  }
  return count;
}
