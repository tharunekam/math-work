"use strict";

/** Construct all translates of verified positive subsets which fit wholly in the left half. */
function translatedFamilies(catalogues, cap, goal, makeCoreSearch) {
  const span = 45;
  const size = 2 ** span;
  const families = [];
  for (let distance = 1; distance < span; distance++) {
    const factor = 2 ** distance;
    // A negative shift's new right half includes the original left half's last distance sites.
    // Their observed occupation gives credit; only a tail of length distance is omitted.
    for (const limit of [17, 18, 19]) {
      if (limit > goal) continue;
      const left = catalogues[limit].filter(([mask]) => mask % factor === 0)
        .map(([mask, witness, sourceLimit]) => [mask / factor, witness, sourceLimit]);
      if (left.length) {
        families.push({shift: -distance, limit, credit: Math.max(0, limit + cap[distance] - goal),
          cutoff: 2 ** (span - distance), index: makeCoreSearch(left)});
      }
      // A positive shift covers the original right half after its first distance sites.
      // Four-term-freeness pays at most cap[distance] for this omitted prefix.
      if (limit + cap[distance] > goal) continue;
      const right = catalogues[limit].filter(([mask]) => mask < size / factor)
        .map(([mask, witness, sourceLimit]) => [mask * factor, witness, sourceLimit]);
      if (right.length) families.push({shift: distance, limit, credit: 0, cutoff: 1, index: makeCoreSearch(right)});
    }
  }
  return families;
}
function popcountSmall(n) {
  let count = 0;
  while (n > 0) {
    count += n % 2;
    n = Math.floor(n / 2);
  }
  return count;
}
function translatedWitness(families, word) {
  for (const family of families) {
    if (family.credit && popcountSmall(Math.floor(word / family.cutoff)) < family.credit) continue;
    if (family.index.find(word)) return family;
  }
  return null;
}
module.exports = {translatedFamilies, translatedWitness};
