// Partial research model. All-c coverage of the additional targets awaits
// verified witnesses for every residual pair returned by this module.
export const cutoff = 9591;
export const smallOffsets = [[],[0],[0],[0,1],[0,1],[0,1],[0,1],[0,1,3],[0,1,3],[0,1,3],[0,1,3],[0,1,3],[0,1,3],[0,1,3,9],[0,1,4,6],[0,1,3,7],[0,1,3,7],[0,1,3,7],[0,1,3,7],[0,1,3,7],[0,1,3,7],[0,1,4,14,16],[0,1,3,7],[0,1,3,8,14],[0,1,3,9,20],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,8,12,18],[0,1,3,7,12],[0,1,3,7,12],[0,1,3,7,12]];
export const largeOffsets = [0, 1, 4, 10, 12, 17];
// Immutable source: dd79f9c504db04fd27d90bbf7ed03ea381ac895e, paired/all-c-targets-560.json,
// with target 167 added by that commit's affine-grid proof.
export const previousTargets = [3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,201,202,204,205,206,207,208,209,210,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,241,242,244,245,247,248,249,250,251,252,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,288,289,291,292,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,328,329,331,332,339,340,342,343,345,346,348,349,350,351,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,374,375,378,379,381,382,394,395,397,398,400,401,402,403,405,406,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,429,430,432,433,434,435,436,437,438,453,454,456,457,461,462,468,469,470,471,472,473,474,475,476,477,478,479,484,485,487,488,490,491,492,493,494,495,496,500,501,516,517,525,526,528,529,531,532,533,534,535,536,537,538,549,550,552,553,555,556,557,558,586,587,589,590,592,593,594,595,598,599,618,619,621,622,630,631,654,655,657,658,660,661,662,663,691,692,697,698,700,701,705,706,729,730,732,733,768,769,771,772,774,775,776,777,779,780,808,809,817,818,849,850,852,853,857,858,894,895,897,898,902,903,934,935,946,947,978,979,981,982,986,987,1029,1030,1032,1033,1069,1070,1116,1117,1119,1120,1122,1123,1124,1125,1173,1174,1213,1214,1216,1217,1266,1267,1269,1270,1314,1315,1366,1367,1369,1370,1425,1426,1473,1474,1528,1529,1531,1532,1536,1537,1641,1642,1702,1703,1818,1819,1885,1886,2004,2005,2007,2008,2133,2134,2202,2203,2334,2335,2544,2545,3148,3149];

export function triangular(n) {
  return n * (n - 1) / 2;
}

export function offsetsFor(order) {
  if (!Number.isSafeInteger(order) || order < 0) throw Error("nonnegative integer order required");
  return order < 35 ? smallOffsets[order] : largeOffsets;
}

// Minimum of the sum of choose(degree, 2), for fixed degree sum and vertex count.
export function pairMinimum(edges, vertices) {
  if (vertices === 0) return edges === 0 ? 0 : Infinity;
  const degree = Math.floor(edges / vertices);
  return vertices * triangular(degree) + (edges % vertices) * degree;
}

// Upper bound on edges in any q-vertex bipartite C4-free graph of degree at most 6.
export function capacity(q) {
  if (!Number.isSafeInteger(q) || q < 0) throw Error("nonnegative integer order required");
  let largest = 0;
  for (let a = 0; a <= Math.floor(q / 2); a++) {
    const b = q - a;
    for (let edges = largest + 1; edges <= Math.min(a * b, 6 * a, 6 * b); edges++) {
      if (pairMinimum(edges, b) <= triangular(a) && pairMinimum(edges, a) <= triangular(b)) {
        largest = edges;
      }
    }
  }
  return largest;
}

export function circulantCapacity(anchorOrder) {
  const order = Math.floor(anchorOrder / 4);
  return order * offsetsFor(order).length;
}

const edgeBounds = Array.from({length: 80}, (_, q) => capacity(q));
const possible = new Uint8Array(cutoff + 1);
for (let s = 0; s < 160; s++) {
  for (let edges = 0; edges <= edgeBounds[Math.floor(s / 2)]; edges++) {
    const palette = triangular(s) - 2 * edges;
    if (palette >= 0 && palette <= cutoff) possible[palette] = 1;
  }
}
export const internalGaps = Array.from(possible, (_, k) => k).filter(k => !possible[k]);
const gapSet = new Set(internalGaps);
export const shifts = [...new Set(internalGaps.flatMap(k => [k + 1, k + 2]))]
  .filter(target => target >= 3).sort((a, b) => a - b);
const previousSet = new Set(previousTargets);
export const additionalTargets = shifts.filter(target => !previousSet.has(target));
export const targetList = additionalTargets;
const additionalSet = new Set(additionalTargets);

export function shiftFor(target) {
  if (gapSet.has(target - 1)) return 1;
  if (gapSet.has(target - 2)) return 2;
  throw Error("target has no certified shift");
}

const realized = new Uint8Array(cutoff + 1);
for (let n = 0; n < 180; n++) {
  for (let edges = 0; edges <= circulantCapacity(n); edges++) {
    const palette = triangular(n) - 2 * edges;
    if (palette >= 0 && palette <= cutoff) realized[palette] = 1;
  }
}
export const finiteMissing = Array.from(realized, (_, k) => k).filter(k => !realized[k]);
const missingSet = new Set(finiteMissing);

// At most 1,635 values are generated for one target.
export function* residualTotalsFor(target) {
  if (!additionalSet.has(target)) throw Error("target is outside the additional list");
  const shift = shiftFor(target);
  for (const internal of finiteMissing) {
    const total = internal + shift;
    if (total > target) yield total;
  }
}

// At most 1,407 targets are generated for one prescribed full palette.
export function* residualTargetsFor(total) {
  for (const target of additionalTargets) {
    if (total > target && missingSet.has(total - shiftFor(target))) yield target;
  }
}

export function residualPairCount() {
  let count = 0;
  for (const target of additionalTargets) {
    for (const total of residualTotalsFor(target)) count++;
  }
  return count;
}
