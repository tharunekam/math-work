// Exact extremal examples for MacroscopicShiftStaircase.md.

function verifySpine(numerator, denominator, copies, radix) {
  if (!Number.isInteger(numerator) || !Number.isInteger(denominator)
      || numerator <= denominator || numerator > 2 * denominator) {
    throw new Error("The ratio must satisfy 1 < numerator/denominator <= 2");
  }
  const length = Math.floor(denominator / (numerator - denominator));
  const base = BigInt(radix);
  const high = base ** BigInt(3 * copies * (2 * length + 1));
  const shift = BigInt(numerator) * high;
  const increment = BigInt(numerator - denominator) * high;
  const colors = [[], [], []];
  let tagIndex = 0;
  const nextTag = () => base ** BigInt(tagIndex++);
  for (const [core, auxiliary] of [[0, 1], [1, 2], [2, 0]]) {
    for (let copy = 0; copy < copies; copy++) {
      const tags = Array.from({length: length + 1}, nextTag);
      for (let j = 0; j <= length; j++) {
        colors[core].push(high + BigInt(j) * increment + tags[j]);
      }
      for (let j = 1; j <= length; j++) {
        const privateTag = nextTag();
        colors[auxiliary].push(high + privateTag);
        colors[auxiliary].push(high + BigInt(denominator) * high + tags[j - 1] + privateTag - tags[j]);
      }
    }
  }
  const colorSize = (3 * length + 1) * copies;
  const points = colors.flat();
  const pointSet = new Set(points);
  if (colors.some(color => color.length !== colorSize) || pointSet.size !== 3 * colorSize) {
    throw new Error("Color cardinality or disjointness fails");
  }
  if (points.some(x => pointSet.has(x + shift))) throw new Error("The shift is a single difference");
  const triples = new Set();
  for (let i = 0; i < points.length; i++) {
    for (let j = i; j < points.length; j++) {
      for (let k = j; k < points.length; k++) {
        const sum = points[i] + points[j] + points[k];
        if (triples.has(sum)) throw new Error("B3 triple-sum uniqueness fails");
        triples.add(sum);
      }
    }
  }
  const colored = new Map();
  for (const x of colors[0]) {
    for (const y of colors[1]) {
      for (const z of colors[2]) colored.set(x + y + z, [x, y, z]);
    }
  }
  let shared = 0;
  let translates = 0;
  for (const [sum, row] of colored) {
    const partner = colored.get(sum + shift);
    if (!partner) continue;
    translates++;
    if (partner.some((x, i) => x === row[i])) shared++;
  }
  const expected = 3 * length * copies * colorSize;
  if (translates !== expected || shared !== expected) throw new Error("Translated-triple count fails");
  const spans = colors.map(color => {
    const sorted = [...color].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    return sorted[sorted.length - 1] - sorted[0];
  });
  const diameter = spans.reduce((a, b) => a > b ? a : b);
  if (shift <= diameter) throw new Error("The shift must exceed the measured color span");
  const actualStep = diameter / (shift - diameter);
  if (actualStep !== BigInt(length)) throw new Error("The measured ratio is on the wrong step");
  if (BigInt(shared) * (3n * actualStep + 1n) !== 3n * actualStep * BigInt(colorSize) ** 2n) {
    throw new Error("The staircase constant is not attained");
  }
  return {numerator, denominator, copies, length, colorSize, unorderedTriples: triples.size, shared};
}

const cases = [[2,1,2,40],[7,4,2,40],[3,2,2,64],[7,5,2,64],[4,3,1,64],[9,7,1,64],[5,4,1,64],[11,9,1,64],[6,5,1,64],[7,6,1,64],[9,8,1,64]];
for (const parameters of cases) console.log(JSON.stringify(verifySpine(...parameters)));
