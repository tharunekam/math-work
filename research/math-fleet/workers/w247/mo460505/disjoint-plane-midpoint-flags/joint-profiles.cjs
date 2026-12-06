'use strict';

function jointProfileBounds(profile, physical) {
  const {models, planes, exteriorLines, sumDegree, disjointPerPlane} = profile;
  const counts = models.map(model => model.counts);
  let localCases = 0;
  for (let m = 0; m <= 4; m++) for (let b = 0; b <= m; b++) {
    for (let c = 0; c <= m - b; c++) {
      const first = 8*m*m + 4*m*b - 2*m*c - (-24 + 28*m + 8*b - 4*c);
      const second = 8*m*m + 4*m*b - 4*m*c - (-24 + 28*m + 8*b - 8*c);
      if (first < 0 || second < 0) throw new Error('Local profile inequality');
      localCases++;
    }
  }
  const orderedPairs = planes * disjointPerPlane;
  const perPair = 6 * physical.uniformEdgeUpper - 169;
  function bound(n) {
    const sumB = 24 * ((planes - n)*counts[0]['0111222'] + n*counts[1]['0111222']);
    const sumC = 24 * ((planes - n)*counts[0]['1111113'] + n*counts[1]['1111113']);
    const fixed = planes * (-24*exteriorLines + 28*sumDegree) - 169*orderedPairs;
    const lowerT = fixed + 8*sumB - 4*sumC;
    const lowerShiftedT = fixed + 8*sumB - 8*sumC + orderedPairs;
    const directSupport = Math.ceil(lowerT/(2*perPair));
    const paritySupport = Math.ceil(lowerShiftedT/(2*(perPair + 1)));
    return {flags: lowerT/3, lowerT, lowerShiftedT, directSupport, paritySupport,
      unorderedPairs: Math.max(directSupport, paritySupport)};
  }
  function singleLineWeights(lines) {
    const product = Array.from({length: 13}, () => new Int8Array(13).fill(-1));
    for (const [a,b,c] of lines) {
      product[a][b] = product[b][a] = c;
      product[b][c] = product[c][b] = a;
      product[c][a] = product[a][c] = b;
    }
    const histogram = {};
    let truncated = 0;
    for (const L of lines) {
      let b = 0, c = 0;
      for (const M of lines) {
        if (L.some(x => M.includes(x))) continue;
        const counts = new Uint8Array(13);
        for (const x of L) for (const y of M) counts[product[x][y]]++;
        if (counts.includes(3)) c++;
        else if (counts.filter(v => v === 2).length === 3) b++;
      }
      const key = `${b},${c}`;
      histogram[key] = (histogram[key] || 0) + 1;
      truncated += Math.min(56, 8*b - 8*c);
    }
    return {histogram, truncated};
  }
  const cyclic = [];
  for (let i = 0; i < 13; i++) for (const triple of [[0,1,4],[0,2,7]]) {
    cyclic.push(triple.map(x => (x+i)%13).sort((a,b) => a-b));
  }
  const removed = new Set(['0,1,4','0,2,7','2,4,9','1,7,9']);
  const noncyclic = cyclic.filter(line => !removed.has(line.join(',')))
    .concat([[1,4,9],[2,7,9],[0,1,7],[0,2,4]]);
  const byLine = [cyclic,noncyclic].map(singleLineWeights);
  if (byLine[0].truncated !== 832 || byLine[1].truncated !== 920) {
    throw new Error('Unexpected single-line profile census');
  }
  const allCyclic = bound(0), allNoncyclic = bound(planes);
  const perExtraNoncyclic = bound(1).flags - allCyclic.flags;
  if (allCyclic.flags !== 2879184 || allNoncyclic.flags !== 4283664 ||
      perExtraNoncyclic !== 960 || perPair !== 221 ||
      allCyclic.unorderedPairs !== 20245 || allNoncyclic.unorderedPairs !== 29075) {
    throw new Error('Unexpected integer certificate');
  }
  return {localCases, orderedPairs, perPair, allCyclic, allNoncyclic, byLine,
    supportingPlanesLower: Math.ceil(planes*(-3840+12*byLine[0].truncated)/(-3840+312*56)),
    perExtraNoncyclic, someCenterLower: Math.ceil(allCyclic.flags/133)};
}

if (require.main === module) {
  console.log(JSON.stringify(jointProfileBounds(require('./receipt.json'),
    require('./physical-pencils.json')), null, 2));
}
