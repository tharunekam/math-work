'use strict';

// Each entry weighs one concrete subset in an orbit, with a common denominator.
const certificates = [
  {
    doubledLineOrbits: 0, denominator: 78,
    orbitWeights: [
      [1, 2406], [3, 205], [5, 347], [7, 296], [27, 109],
      [37, 12], [39, 177], [43, 220], [57, 73], [85, 71],
      [149, 144], [163, 40], [165, 142]
    ]
  },
  {
    doubledLineOrbits: 1, denominator: 3276,
    orbitWeights: [
      [1, 74928], [3, 12553], [5, 32359], [15, 157], [23, 9275],
      [27, 5521], [39, 8197], [45, 115], [85, 3508], [91, 2123],
      [135, 3023], [149, 1345], [165, 5371], [173, 2273]
    ]
  },
  {
    doubledLineOrbits: 2, denominator: 936,
    orbitWeights: [
      [1, 21408], [3, 8259], [5, 4573], [15, 797], [27, 2184],
      [39, 1172], [71, 544], [87, 76], [135, 2416], [149, 2315],
      [163, 489], [165, 515], [173, 430], [331, 750]
    ]
  },
  {
    doubledLineOrbits: 3, denominator: 4719,
    orbitWeights: [
      [1, 86244], [3, 54573], [5, 20163], [23, 3660], [39, 4874],
      [55, 10098], [91, 913], [133, 39756], [135, 6170], [149, 6137],
      [165, 4043], [167, 6536], [173, 41], [241, 391]
    ]
  }
];

function size(mask) {
  let total = 0;
  for (let m = mask; m; m &= m-1) total++;
  return total;
}

function lineMask(base, shift) {
  return base.reduce((mask,x) => mask | (1 << ((x+shift)%13)), 0);
}

function orbit(mask) {
  const result = new Set();
  for (const a of [1,3,9]) for (let b = 0; b < 13; b++) {
    let image = 0;
    for (let x = 0; x < 13; x++) {
      if (mask & (1 << x)) image |= 1 << ((a*x+b)%13);
    }
    result.add(image);
  }
  return result;
}

const lineOrbits = [[0,1,4], [0,2,7]].map(base =>
  new Set(Array.from({length:13}, (_, shift) => lineMask(base,shift))));
const summaries = [];
for (const {doubledLineOrbits, denominator, orbitWeights} of certificates) {
  const weights = new Map();
  for (const [mask, numerator] of orbitWeights) {
    if (!(size(mask) <= 5 && Number.isSafeInteger(numerator) && numerator > 0)) {
      throw new Error('Invalid intersection or weight');
    }
    for (const image of orbit(mask)) {
      if (weights.has(image)) throw new Error('Two positive orbits coincide');
      weights.set(image,numerator);
    }
  }
  let equations = 0;
  for (let T = 0; T < 8192; T++) {
    const k = size(T);
    if (k > 3) continue;
    let target = [1319,259,47,7][k];
    for (const [i, lines] of lineOrbits.entries()) {
      if (lines.has(T)) target = 11 + 12*((doubledLineOrbits >> i) & 1);
    }
    let observed = 0;
    for (const [S,numerator] of weights) if ((T & S) === T) observed += numerator;
    if (observed !== denominator*target) throw new Error('Named margin failed on mask ' + T);
    equations++;
  }
  summaries.push({doubledLineOrbits, denominator, checkedEquations:equations,
    positiveSubsetOrbits:orbitWeights.length, positiveLabelledSubsets:weights.size});
}
console.log(JSON.stringify(summaries,null,2));
