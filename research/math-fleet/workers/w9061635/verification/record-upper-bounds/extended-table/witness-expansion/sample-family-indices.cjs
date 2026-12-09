"use strict";

function sampleFamilyIndices(total, minimum, count, seed) {
  if (!Number.isSafeInteger(total) || !Number.isSafeInteger(minimum) ||
      !Number.isSafeInteger(count) || minimum < 0 || count < 0 || minimum + count > total) {
    throw new Error("invalid sampling range");
  }
  let state = seed >>> 0;
  if (state === 0) throw new Error("the seed must be nonzero");
  const selected = new Set();
  while (selected.size < count) {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    selected.add(minimum + (state >>> 0) % (total - minimum));
  }
  return [...selected];
}

module.exports = { sampleFamilyIndices };
