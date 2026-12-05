// Exact finite checks for the sharp families in MacroscopicSharedShifts.md.

function testCase(length, copies, radix) {
  const base = BigInt(radix);
  const colorPairs = [[0, 1], [0, 2], [1, 2]];
  const colors = [[], [], []];
  const cellCount = 3 * copies * length;
  const chainCount = 3 * copies;
  const highPlace = base ** BigInt(cellCount + chainCount);
  const shift = 2n * highPlace;
  const colorSize = 2 * length * copies;
  let chainIndex = 0;
  let cellIndex = 0;
  for (const [left, right] of colorPairs) {
    for (let copy = 0; copy < copies; copy++, chainIndex++) {
      const chainTag = base ** BigInt(cellCount + chainIndex);
      for (let step = 0; step < length; step++, cellIndex++) {
        const privateTag = base ** BigInt(cellIndex);
        const center = BigInt(step + 1) * highPlace;
        colors[left].push(center + privateTag);
        colors[right].push(center + chainTag - privateTag);
      }
    }
  }
  const points = colors.flat();
  const pointSet = new Set(points);
  if (points.some(x => pointSet.has(x + shift))) {
    throw new Error("The test shift is a single difference");
  }
  const tripleSums = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const sum = points[i] + points[j] + points[k];
        if (tripleSums.has(sum)) throw new Error("Triple sum collision");
        tripleSums.add(sum);
      }
    }
  }
  const recordCounts = [];
  for (const [left, right] of colorPairs) {
    const pairSums = new Set();
    for (const x of colors[left]) {
      for (const y of colors[right]) pairSums.add(x + y);
    }
    let records = 0;
    for (const sum of pairSums) {
      if (pairSums.has(sum + shift)) records++;
    }
    recordCounts.push(records);
  }
  const coloredTriples = new Map();
  for (const x of colors[0]) {
    for (const y of colors[1]) {
      for (const z of colors[2]) coloredTriples.set(x + y + z, [x, y, z]);
    }
  }
  let shared = 0;
  let translates = 0;
  for (const [sum, row] of coloredTriples) {
    const other = coloredTriples.get(sum + shift);
    if (!other) continue;
    translates++;
    if (row.some((x, color) => x === other[color])) shared++;
  }
  const expectedPerPair = (length - 1) * copies;
  if (recordCounts.some(count => count !== expectedPerPair)) {
    throw new Error("Adjacent-cell pair count disagrees with enumeration");
  }
  if (shared !== 3 * expectedPerPair * colorSize || translates !== shared) {
    throw new Error("Colored-triple count disagrees with enumeration");
  }
  const spans = colors.map(color => {
    const ordered = [...color].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    return ordered[ordered.length - 1] - ordered[0];
  });
  const diameter = spans.reduce((a, b) => a > b ? a : b);
  if (BigInt(shared) * (2n * diameter + shift) > 3n * BigInt(colorSize ** 2) * diameter) {
    throw new Error("Macroscopic upper bound fails");
  }
  return { length, copies, radix, colorSize, unorderedTriples: tripleSums.size, shared, recordCounts };
}

const cases = [[2,1,16],[2,2,20],[2,3,24],[3,1,24],[3,2,32],[4,2,40],[5,2,50],[6,2,64]];
for (const parameters of cases) console.log(JSON.stringify(testCase(...parameters)));
