// Independent integer certificate for 13 three-term progressions on twelve sites.
// Run with Node.js, with no packages: node thirteen.mjs
function expect(condition, message) {
  if (!condition) throw new Error(message);
}

function permutations(items) {
  if (items.length === 0) return [[]];
  return items.flatMap((item, i) => permutations(items.filter((_,j) => i !== j))
    .map(suffix => [item, ...suffix]));
}
const four = permutations([0,1,2,3]);
const first = [0,1,2,3].map(j => [0,4+j,8+j]);
const paths = [[[0,1],[1,2],[2,3]], [[0,2],[1,3],[3,0]], [[0,3],[2,0],[3,1]]];
const template = [...first, ...paths.flatMap((row,i) => row.map(([j,k]) => [i+1,4+j,8+k]))];

// The unique full row in each coordinate follows from the no-alternating-cycle lemma.
function hasAlternatingCycle(triples) {
  for (let axis = 0; axis < 3; axis++) {
    const labels = [...new Set(triples.map(row => row[axis]))];
    for (let i = 0; i < labels.length; i++) for (let j = i+1; j < labels.length; j++) {
      const parent = Array.from({length:12}, (_,k) => k);
      function root(v) {
        while (v !== parent[v]) v = parent[v];
        return v;
      }
      for (const row of triples) {
        if (row[axis] !== labels[i] && row[axis] !== labels[j]) continue;
        const x = root(row[(axis+1)%3]), y = root(row[(axis+2)%3]);
        if (x === y) return true;
        parent[x] = y;
      }
    }
  }
  return false;
}

// An A-row of size three together with the full identity row is a path on four
// indices after identifying B_j and C_j. Its ordered vertices form a permutation.
function patternKey(triples) {
  let best = "";
  for (const perm of four) {
    const rows = [1,2,3].map(i => triples.filter(t => t[0] === i)
      .map(([,b,c]) => String(perm[b-4])+perm[c-8]).sort().join(",")).sort().join("/");
    if (best === "" || rows < best) best = rows;
  }
  return best;
}

function verifyOrbits() {
  const key = patternKey(template);
  let patterns = 0;
  const rows = four.map(p => [[p[0],p[1]], [p[1],p[2]], [p[2],p[3]]]);
  function visit(a, used, triples) {
    if (a === 4) {
      if (hasAlternatingCycle(triples)) return;
      expect(patternKey(triples) === key, "Unexpected incidence orbit");
      patterns++;
      return;
    }
    for (const row of rows) {
      const bits = row.reduce((mask,[j,k]) => mask | (1 << (4*j+k)), 0);
      if (!(used & bits)) visit(a+1, used|bits, [...triples, ...row.map(([j,k]) => [a,4+j,8+k])]);
    }
  }
  visit(1,0,first);
  expect(patterns === 144, "Unexpected normalized incidence count");
  return patterns;
}

// Permute residue classes and their labels, preserving degrees and the incidence set.
function automorphisms() {
  const groups = [0,1,2].map(c => [0,1,2,3].map(i => 4*c+i));
  const degree = groups.flat().map(v => template.filter(t => t.includes(v)).length);
  const key = t => t.slice().sort((a,b) => a-b).join(",");
  const edges = new Set(template.map(key));
  const maps = [];
  for (const groupMap of permutations([0,1,2])) {
    const options = groups.map((g,k) => permutations(groups[groupMap[k]])
      .filter(p => p.every((v,i) => degree[v] === degree[g[i]])));
    for (const a of options[0]) for (const b of options[1]) for (const c of options[2]) {
      const map = [...a,...b,...c];
      if (template.every(t => edges.has(key(t.map(i => map[i]))))) maps.push(map);
    }
  }
  return maps;
}

// [parity mask, site i, site j, nonzero d, pairs [row index, multiplier]].
// The integer weighted sum of the midpoint equations is exactly d*(x_i-x_j).
const certificates = [
  [15,0,2,-10,[[0,2],[1,1],[3,2],[4,-1],[5,1],[7,-1],[8,-2],[9,-2]]],
  [31,9,10,-3,[[1,1],[2,-1],[4,2],[6,1],[7,-2],[8,-1]]],
  [47,9,11,3,[[1,-2],[2,-1],[4,-1],[6,1],[7,1],[8,2]]],
  [63,0,1,-3,[[1,1],[2,2],[4,-1],[6,-2],[7,1],[8,-1]]],
  [79,10,11,3,[[1,-1],[2,-2],[4,1],[6,2],[7,-1],[8,1]]],
  [95,0,2,3,[[1,-2],[2,-1],[4,-1],[6,1],[7,1],[8,2]]],
  [111,1,2,3,[[1,-1],[2,1],[4,-2],[6,-1],[7,2],[8,1]]],
  [125,4,6,3,[[1,-1],[2,1],[4,-2],[6,2],[7,-1],[8,1]]],
  [127,0,2,3,[[2,-1],[3,-2],[7,1],[9,2],[10,-1],[11,1]]],
  [187,5,7,-3,[[0,-1],[1,1],[8,2],[9,-2],[10,1],[12,-1]]]
];

function verifyIntegers() {
  const full = (1 << 12)-1, autos = automorphisms(), reps = new Set();
  let admissible = 0;
  for (let mask = 0; mask <= full; mask++) {
    if (template.some(t => t.every(i => ((mask >> i) & 1) === ((mask >> t[0]) & 1)))) continue;
    admissible++;
    let representative = full;
    for (const perm of autos) {
      const image = perm.reduce((v,j,i) => v | (((mask >> j) & 1) << i), 0);
      representative = Math.min(representative,image,full^image);
    }
    reps.add(representative);
  }
  expect(reps.size === certificates.length, "Missing parity orbit");
  for (const [mask,i,j,d,weights] of certificates) {
    expect(reps.delete(mask) && i !== j && d !== 0, "Invalid parity representative");
    const equation = Array(12).fill(0);
    for (const [row,weight] of weights) {
      const triple = template[row];
      const odds = triple.filter(v => (mask >> v) & 1).length;
      expect(odds === 1 || odds === 2, "Monochromatic progression");
      for (const v of triple) {
        const middle = ((mask >> v) & 1) === Number(odds === 1);
        equation[v] += weight * (middle ? -2 : 1);
      }
    }
    expect(equation.every((v,k) => v === (k === i ? d : k === j ? -d : 0)),
      "Invalid integer certificate at parity mask " + mask);
  }
  return {automorphisms:autos.length, parityMasks:admissible, integerCertificates:certificates.length};
}

console.log(JSON.stringify({normalizedPatterns:verifyOrbits(), ...verifyIntegers()}));
