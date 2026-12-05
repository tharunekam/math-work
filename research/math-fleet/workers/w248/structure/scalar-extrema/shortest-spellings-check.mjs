import assert from "node:assert/strict";

function countShortestWords(modulus, scalar, projective) {
  const n = modulus;
  function pack(a, b, c, d) {
    return ((a * n + b) * n + c) * n + d;
  }
  function unpack(code) {
    const d = code % n;
    code = (code - d) / n;
    const c = code % n;
    code = (code - c) / n;
    const b = code % n;
    return [(code - b) / n, b, c, d];
  }
  function matrixKey(a, b, c, d) {
    const direct = pack(a, b, c, d);
    if (!projective) return direct;
    return Math.min(direct, pack((n-a)%n, (n-b)%n, (n-c)%n, (n-d)%n));
  }
  function neighbours(code) {
    const [a, b, c, d] = unpack(code);
    const result = [
      matrixKey(b, (n-a)%n, d, (n-c)%n),
      matrixKey(a, (a+b)%n, c, (c+d)%n),
      matrixKey(a, (b+n-a)%n, c, (d+n-c)%n),
    ];
    if (!projective) result.push(matrixKey((n-b)%n, a, (n-d)%n, c));
    return result;
  }

  const identity = matrixKey(1, 0, 0, 1);
  const target = matrixKey(scalar, 0, 0, scalar);
  const states = new Map([[identity, {distance: 0, words: 1n}]]);
  const queue = [identity];
  let targetDistance = Infinity;
  for (let index = 0; index < queue.length; index++) {
    const current = queue[index];
    const {distance, words} = states.get(current);
    if (distance >= targetDistance) break;
    for (const next of neighbours(current)) {
      const known = states.get(next);
      if (!known) {
        states.set(next, {distance: distance + 1, words});
        queue.push(next);
        if (next === target) targetDistance = distance + 1;
      } else if (known.distance === distance + 1) {
        known.words += words;
      }
    }
  }
  const result = states.get(target);
  assert.ok(result, "The chosen scalar must be reachable");
  return {modulus, scalar, projective, distance: result.distance, words: String(result.words)};
}

const results = [
  countShortestWords(33, 10, false),
  countShortestWords(33, 10, true),
  countShortestWords(33, 23, false),
];
assert.deepEqual(results.map(r => [r.distance, r.words]), [[16,"64"],[16,"8"],[16,"64"]]);
console.log(JSON.stringify(results, null, 2));
