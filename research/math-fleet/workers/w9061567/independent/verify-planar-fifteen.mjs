import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

/*
 * Exhaustive finite evaluation of the geometric antecedent and joined conclusion
 * in the registered H3 definition (reduction blob b27d6c85ab828ad1375ba3eb675065ee0904f227).
 * The ordered points are numbered 0 through 15. The total Boolean coloring is
 * g(a,b,c) = (det(P_b-P_a,P_c-P_a) > 0), including unordered or repeated inputs.
 * Every occurrence of g in the quantified combinatorial predicates uses a<b<c.
 */
const n = 16;
const target = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3";
const pins = [
  [6,7,8,true], [7,8,9,true], [5,6,7,false], [8,9,10,false],
  [2,3,4,false], [11,12,13,true], [7,8,10,false], [4,5,6,true],
];

function allSubsets() {
  const bySize = Array.from({ length: 7 }, () => []);
  for (let mask = 1; mask < 1 << n; mask++) {
    const elements = [];
    for (let i = 0; i < n; i++) if (mask & (1 << i)) elements.push(i);
    if (elements.length >= 3 && elements.length <= 6) bySize[elements.length].push({ mask, elements });
  }
  assert.deepEqual(bySize.map(a => a.length).slice(3), [560, 1820, 4368, 8008]);
  return bySize;
}

function index(a, b, c) {
  return (n * a + b) * n + c;
}

function exactColor(data) {
  assert.equal(data.x.length, n);
  assert.equal(data.y.length, n);
  assert(data.x.every(Number.isSafeInteger) && data.y.every(Number.isSafeInteger));
  const x = data.x.map(BigInt), y = data.y.map(BigInt);
  for (let i = 1; i < n; i++) assert(x[i - 1] < x[i]);
  const g = new Uint8Array(n ** 3);
  let minimum, maximum = 0n, positive = 0;
  for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) for (let c = 0; c < n; c++) {
    const area = (x[b]-x[a]) * (y[c]-y[a]) - (x[c]-x[a]) * (y[b]-y[a]);
    g[index(a,b,c)] = Number(area > 0n);
    if (a < b && b < c) {
      assert.notEqual(area, 0n);
      const value = area > 0n ? area : -area;
      if (minimum === undefined || value < minimum) minimum = value;
      if (value > maximum) maximum = value;
      positive += Number(area > 0n);
    }
  }
  return { g, positive, minimum: minimum.toString(), maximum: maximum.toString() };
}

function verifyFixture(data, bySize) {
  const { g, positive, minimum, maximum } = exactColor(data);
  const color = (a,b,c) => g[index(a,b,c)];
  const patternCounts = {};
  for (const { elements: [a,b,c,d] } of bySize[4]) {
    const p = color(a,b,c), q = color(a,b,d), r = color(a,c,d), s = color(b,c,d);
    // Literal translation of the three alternatives of packet.
    assert((p === q && q === r) || (p === q && r === s) || (q === r && r === s));
    const word = [p,q,r,s].join("");
    patternCounts[word] = (patternCounts[word] ?? 0) + 1;
  }
  for (const [a,b,c,t] of pins) assert.equal(Boolean(color(a,b,c)), t);

  const monochromatic = Array.from({ length: 7 }, () => [0, 0]);
  let firstFalseFive;
  // A chain of a prescribed size and color, grouped by its exact endpoints.
  const chains = new Map();
  function key(k, t, a, b) { return [k, t, a, b].join("/"); }
  for (let k = 3; k <= 6; k++) {
    for (const { mask, elements: e } of bySize[k]) {
      let allTrue = true, allFalse = true, chainTrue = true, chainFalse = true;
      for (let i = 0; i < k; i++) for (let j = i+1; j < k; j++) for (let l = j+1; l < k; l++) {
        const a = e[i], b = e[j], c = e[l], bit = color(a,b,c);
        if (bit) allFalse = false;
        else allTrue = false;
        // Exactly one selected x is strictly between a and c, namely b.
        const openInterval = ((1 << c) - 1) ^ ((1 << (a+1)) - 1);
        if ((mask & openInterval) === 1 << b) {
          if (bit) chainFalse = false;
          else chainTrue = false;
        }
      }
      monochromatic[k][0] += Number(allFalse);
      monochromatic[k][1] += Number(allTrue);
      if (k === 5 && allFalse && !firstFalseFive) firstFalseFive = e;
      for (const [t, valid] of [[0, chainFalse], [1, chainTrue]]) {
        if (!valid || k === 6) continue;
        const id = key(k, t, e[0], e.at(-1));
        if (!chains.has(id)) chains.set(id, []);
        chains.get(id).push(e);
      }
    }
  }
  assert.equal(monochromatic[5][1], 0);
  assert(monochromatic[5][0] > 0);
  assert.equal(monochromatic[6][0], 0);

  // For strictly ordered finite sets the joined bounds force lo=min(A)=min(B)
  // and hi=max(A)=max(B). Enumerate both colors' sets for every endpoint pair.
  const joined = [];
  for (const [leftSize, rightSize] of [[4,4], [5,3]]) {
    for (let lo = 0; lo < n; lo++) for (let hi = lo+1; hi < n; hi++) {
      const left = chains.get(key(leftSize,0,lo,hi)) ?? [];
      const right = chains.get(key(rightSize,1,lo,hi)) ?? [];
      if (left.length && right.length) {
        joined.push({
          lo, hi, mode: 10*leftSize + rightSize, span: hi-lo,
          falseChains: left.length, trueChains: right.length,
          orderedPairs: left.length * right.length,
          firstFalseChain: left[0], firstTrueChain: right[0],
        });
      }
    }
  }
  assert.equal(joined.length, 1);
  assert(joined.every(j => j.span === data.span && j.mode === data.mode));
  return {
    span: data.span, mode: data.mode, positiveOrientations: positive,
    minAbsDoubledArea: minimum, maxAbsDoubledArea: maximum, patternCounts,
    trueFives: monochromatic[5][1], falseFives: monochromatic[5][0],
    falseSixes: monochromatic[6][0], firstFalseFive, joined,
  };
}

function checkAll(data) {
  const expected = [544,553,644,653,744,753,844,853,944,953,1044,1053,1144,1153,1253];
  assert.deepEqual(data.map(d => 100*d.span + d.mode).sort((a,b) => a-b), expected);
  const subsets = allSubsets();
  const results = data.map(d => verifyFixture(d, subsets));
  return { target, configurations: results.length, subsetsPerConfiguration: {
    triples: 560, packets: 1820, five: 4368, six: 8008, fixedPins: 8, endpointPairsPerJoinType: 120,
  }, results };
}

const input = readFileSync(new URL("./planar-profiles.json", import.meta.url));
const gitHash = createHash("sha1").update("blob " + input.length + "\0").update(input).digest("hex");
assert.equal(gitHash, "74bf4936439b4ebb7bd7f26c82e13123507d01c4");
console.log(JSON.stringify(checkAll(JSON.parse(input.toString("utf8"))), null, 2));
