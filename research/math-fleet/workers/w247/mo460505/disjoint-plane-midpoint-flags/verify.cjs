'use strict';

// Run with Node.js. No external package, network resource, or randomized search is used.
function midpointFlags() {
  function assert(condition, label) {
    if (!condition) throw new Error(label);
  }

  function sorted(triple) {
    return triple.slice().sort((a, b) => a - b);
  }

  const cyclic = [];
  for (let i = 0; i < 13; i++) {
    for (const base of [[0, 1, 4], [0, 2, 7]]) {
      cyclic.push(sorted(base.map(x => (x + i) % 13)));
    }
  }
  const removed = [[0, 1, 4], [0, 2, 7], [2, 4, 9], [1, 7, 9]];
  const added = [[1, 4, 9], [2, 7, 9], [0, 1, 7], [0, 2, 4]];
  const changed = cyclic.filter(line => !removed.some(old => old.join() === line.join())).concat(added);

  function census(blocks) {
    assert(blocks.length === 26, 'number of lines');
    const product = Array.from({length: 13}, (_, i) =>
      Array.from({length: 13}, (_, j) => i === j ? i : -1));
    for (const line of blocks) {
      assert(new Set(line).size === 3, 'degenerate line');
      for (const a of line) for (const b of line) {
        if (a === b) continue;
        assert(product[a][b] === -1, 'pair lies on two lines');
        product[a][b] = line.find(x => x !== a && x !== b);
      }
    }
    assert(product.every(row => row.every(x => x >= 0)), 'uncovered pair');
    const counts = {'1111122': 0, '0111222': 0, '1111113': 0};
    for (let i = 0; i < blocks.length; i++) for (let j = 0; j < i; j++) {
      const first = blocks[i], second = blocks[j];
      if (first.some(a => second.includes(a))) continue;
      const buckets = new Array(13).fill(0);
      for (const a of first) for (const b of second) buckets[product[a][b]]++;
      const profile = buckets.filter((_, x) => !first.includes(x) && !second.includes(x))
        .sort((a, b) => a - b).join('');
      assert(Object.hasOwn(counts, profile), 'unrecognized midpoint profile');
      counts[profile]++;
    }
    assert(Object.values(counts).reduce((a, b) => a + b, 0) === 130, 'line pairs');
    return counts;
  }

  const models = [census(cyclic), census(changed)];
  assert(models[0]['1111113'] === 0 && models[1]['1111113'] === 10, 'two nonisomorphic designs');
  const planes = 1463, disjointPerPlane = 240;
  const exteriorLines = 2120, sumDegree = 3120;
  const meanFloor = Math.floor(sumDegree / exteriorLines);
  const remainder = sumDegree % exteriorLines;
  const sumSquares = (exteriorLines - remainder) * meanFloor ** 2
    + remainder * (meanFloor + 1) ** 2;
  const lowerEdgesPerPlane = 2 * sumSquares;
  const low = 24, high = 24 + 2 * 12 * Math.floor(10 / 3);
  const correction = models.map(w => 4 * low * w['0111222'] - 2 * high * w['1111113']);
  const threeTimesLower = planes * (4 * lowerEdgesPerPlane + Math.min(...correction) - 169 * disjointPerPlane);
  const evenLower = 2 * Math.ceil(threeTimesLower / 6);
  assert(evenLower === 2629500, 'ordered flag bound');
  for (let s = 0; s <= 13; s++) {
    assert(s * (s - 2) * (s - 3) >= 0, 'pointwise third moment');
  }
  return {models, planes, disjointPerPlane, exteriorLines, sumDegree, sumSquares,
    lowerEdgesPerPlane, disjointExtensionsPerSide: [low, high],
    correction, threeTimesLower, evenLower, allFlags: planes * 120 * 260};
}

console.log(JSON.stringify(midpointFlags(), null, 2));
