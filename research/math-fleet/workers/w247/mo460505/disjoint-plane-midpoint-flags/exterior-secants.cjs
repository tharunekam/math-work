'use strict';

// Exact necessary exterior-degree profiles. No ambient design is assumed to exist.
function minimumPairs(blockCount, incidences) {
  const q = Math.floor(incidences / blockCount);
  const r = incidences % blockCount;
  return blockCount * q * (q - 1) / 2 + r * q;
}

function respectsPairCounts(degrees) {
  const sorted = degrees.slice().sort((a, b) => a - b);
  let smallestSum = 0;
  let largestSum = 0;
  for (let size = 1; size <= sorted.length; size++) {
    smallestSum += sorted[size - 1];
    largestSum += sorted[sorted.length - size];
    // The left side is convex in the secant-degree sum for each fixed size.
    for (const sum of [smallestSum, largestSum]) {
      const lower = minimumPairs(26, 2 * sum) + minimumPairs(26, sum)
        + minimumPairs(91, 13 * size - 3 * sum);
      if (lower > size * (size - 1) / 2) return false;
    }
  }
  return true;
}

let spectralAndParity = 0;
const survivors = [];
for (let holes = 0; holes <= 53; holes++) {
  for (let threes = 0; threes <= 53; threes++) {
    for (let fours = 0; fours <= 53; fours++) {
      const ones = 28 - 2 * holes + threes + 2 * fours;
      const twos = 25 + holes - 2 * threes - 3 * fours;
      if (ones < 0 || twos < 0) continue;
      const norm = 24 * (14 - holes - threes - 3 * fours);
      const oddSecants = Math.max(0, 26 - 2 * twos - 4 * fours);
      const oddSingletons = Math.max(0, 91 - 13 * holes - 7 * twos - fours);
      if (norm < oddSecants + oddSingletons) continue;
      spectralAndParity++;
      const profile = [holes, ones, twos, threes, fours];
      const degrees = profile.flatMap((count, value) => Array(count).fill(value));
      if (degrees.length !== 53 || degrees.reduce((a, b) => a + b) !== 78) {
        throw new Error('Exterior-degree marginal failed');
      }
      if (respectsPairCounts(degrees)) survivors.push(profile);
    }
  }
}

const maxima = [0, 1, 2, 3, 4].map(fours =>
  Math.max(...survivors.filter(a => a[4] === fours).map(a => a[3])));
if (spectralAndParity !== 244 || survivors.length !== 223 ||
    String(maxima) !== '9,7,5,2,0') throw new Error('Exterior-profile census changed');
console.log(JSON.stringify({
  directions: 66,
  exteriorDirections: 53,
  spectralAndParityProfiles: spectralAndParity,
  profilesAfterSubsetPairTests: survivors.length,
  maxThreeSecantDirectionsByNumberOfFourSecantDirections: maxima,
  fourteenHoleProfile: survivors.filter(a => a[0] === 14),
  tenPointsWithTotalDegreeThirty: {
    emptyBlockPairsAtLeast: minimumPairs(26, 60),
    secantBlockPairsAtLeast: minimumPairs(26, 30),
    allPairs: 45
  }
}, null, 2));
