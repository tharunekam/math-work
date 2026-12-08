"use strict";

/** Exact rank of the first d right sites under the known left half.  Every
 * four-progression extending the known half has at least one right site. */
function constrainedPrefixes(width) {
  const byRight = Array.from({length: 2**width}, () => []);
  for (let a = 0; a < 45 + width; a++) {
    for (let step = 1; a+3*step < 45+width; step++) {
      const ap = [a, a+step, a+2*step, a+3*step];
      let lo = 0, hi = 0, right = 0;
      for (const site of ap) {
        if (site < 32) lo |= 1 << site;
        else if (site < 45) hi |= 1 << (site-32);
        else right |= 1 << (site-45);
      }
      if (right) byRight[right].push([lo, hi]);
    }
  }
  const masks = Array.from({length: 2**width}, (_, mask) => {
    let count = 0;
    for (let bits = mask; bits; bits &= bits-1) count++;
    return [mask,count];
  }).sort((a,b) => b[1]-a[1]);
  return function cap(word, d) {
    const lo = word|0, hi = Math.floor(word / 2**32);
    const banned = [];
    const end = 2**d;
    for (let right = 1; right < end; right++) {
      for (const [lower,upper] of byRight[right]) {
        if ((lo&lower)===lower && (hi&upper)===upper) { banned.push(right); break; }
      }
    }
    for (const [mask,count] of masks) {
      if (mask < end && !banned.some(edge => (mask&edge)===edge)) return count;
    }
    throw Error("empty selection should be admissible");
  };
}
function positiveFamilies(catalogues, goal, makeCoreSearch) {
  const families = [];
  for (const limit of [17,18,19]) if (limit <= goal) {
    for (let shift=1; shift<45; shift++) {
      const cutoff=2**(45-shift);
      const rows = catalogues[limit].filter(([mask])=>mask<cutoff)
        .map(([mask,word,target])=>[mask*2**shift,word,target]);
      if (rows.length) families.push({shift,limit,index:makeCoreSearch(rows)});
    }
  }
  return families;
}
module.exports={constrainedPrefixes,positiveFamilies};
