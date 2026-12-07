// Verify forced triangular minors and integer factorizations for the five-cycle.
const vertices = [0, 1, 2, 3, 4];
const pairs = vertices.flatMap((x, i) => vertices.slice(i + 1).map(y => [x, y]));
const cyclic = (x, y) => Math.abs(x - y) === 1 || Math.abs(x - y) === 4;
const pairIndex = (x, y) => pairs.findIndex(([a,b]) => a === Math.min(x,y) && b === Math.max(x,y));
const permutations = (xs, n) => n === 0 ? [[]] :
  xs.flatMap(x => permutations(xs.filter(y => y !== x), n - 1).map(tail => [x, ...tail]));
const countBits = n => n.toString(2).replaceAll("0", "").length;
const maxErrors = [4, 3, 1];
const counts = [0, 0, 0];
const exceptional = [];
const certificates = [];
for (let n = 1; n <= 3; n++) {
  const table = new Array(1024).fill(0);
  const choices = permutations(vertices, n);
  for (let mask = 0; mask < 1024; mask++) {
    const size = countBits(mask);
    if (size > maxErrors[n-1] && !(n === 3 && size === 2)) continue;
    let found = false;
    for (const rows of choices) {
      for (const cols of choices) {
        let valid = true;
        for (let i = 0; i < n; i++) {
          for (let j = 0; j <= i; j++) {
            const x = rows[i], y = cols[j];
            if (x === y || (mask & (1 << pairIndex(x,y))) || cyclic(x,y) !== (i === j)) valid = false;
          }
        }
        if (valid) {
          table[mask] = [...rows, ...cols].reduceRight((acc, x) => 5 * acc + x, 0);
          found = true;
          break;
        }
      }
      if (found) break;
    }
    if (!found && n === 3 && size === 2) {
      exceptional.push(mask);
    } else {
      if (!found) throw Error("Missing triangular minor for " + [n, mask]);
      counts[n-1]++;
    }
  }
  certificates.push(table);
}

const upper = [
  {left: vertices.map(() => []), right: []},
  {left: [[1],[1],[0],[0],[0]], right: [[1,1,0,0,0]]},
  {left: [[1,0],[-1,1],[1,0],[0,1],[0,1]], right: [[0,1,0,1,1],[1,0,1,1,1]]},
  {left: [[1,0,0],[0,1,0],[0,0,1],[1,1,0],[0,1,1]],
   right: [[-1,1,0,0,1],[1,-1,1,0,0],[0,1,-1,1,0]]}
];
const expected = [5, 4, 2, 0];
const fits = upper.map(({left, right}, r) => {
  const entries = left.map(row => vertices.map(j => row.reduce((total, x, k) => total + x * right[k][j], 0)));
  const errors = pairs.filter(([x,y]) => entries[x][y] !== Number(cyclic(x,y)) || entries[y][x] !== Number(cyclic(x,y)));
  if (errors.length !== expected[r]) throw Error("Incorrect integer witness");
  return {rankAtMost: r, errors};
});
const modelChords = [[0,3], [2,4]];
const rotations = vertices.map(shift => modelChords.reduce((mask, [a,b]) =>
  mask | (1 << pairIndex((a+shift)%5,(b+shift)%5)), 0)).sort((a,b) => a-b);
if (JSON.stringify(rotations) !== JSON.stringify(exceptional)) throw Error("Unexpected two-pair supports");
if (JSON.stringify(counts) !== JSON.stringify([386,176,51])) throw Error("Missing masks");
console.log(JSON.stringify({triangularCertificates: counts, exceptionalTwoPairMasks: exceptional, fits}));

// For the exceptional chord set, the submatrix on rows (0,1) and columns
// (4,2) is the identity. Every rank-two row is determined by those two entries.
const modelMask = (1 << pairIndex(0,3)) | (1 << pairIndex(2,4));
function classifyModel(q) {
  const field = Array.from({length: q}, (_, i) => i);
  const accepted = new Set();
  const expected = new Set();
  const plus = (a,b) => (a + b) % q;
  const times = (a,b) => (a * b) % q;
  const agrees = (i,row) => vertices.every(j => i === j ||
    (modelMask & (1 << pairIndex(i,j))) !== 0 || row[j] === Number(cyclic(i,j)));
  for (const d0 of field) for (const d1 of field) for (const a of field) {
    const r0 = [d0,1,0,a,1], r1 = [1,d1,1,0,0];
    const combination = (u,v) => r0.map((x,j) => plus(times(u,x),times(v,r1[j])));
    const r3 = combination(1,1);
    if (!agrees(3,r3)) continue;
    const options = [[],[]];
    for (const u of field) for (const v of field) {
      const row = combination(u,v);
      if (agrees(2,row)) options[0].push(row);
      if (agrees(4,row)) options[1].push(row);
    }
    for (const r2 of options[0]) for (const r4 of options[1]) {
      accepted.add([r0,r1,r2,r3,r4].flat().join(","));
    }
  }
  for (const a of field.slice(1)) {
    const c = field.find(x => times(a,x) === 1);
    if (c === undefined) throw Error("Modulus is not prime");
    const M = [[plus(a,q-1),1,0,a,1],[1,q-1,1,0,0],[0,1,plus(c,q-1),1,c],
      [a,0,1,a,1],[1,0,c,1,c]];
    expected.add(M.flat().join(","));
  }
  if (accepted.size !== q-1 || [...accepted].some(m => !expected.has(m))) {
    throw Error("Equality case mismatch over F_" + q);
  }
  return {fieldOrder: q, extremaOnFixedSupport: accepted.size, allRotations: 5 * accepted.size};
}
console.log(JSON.stringify({rankTwoEqualityCases: [2,3,5,7,11,13].map(classifyModel)}));

// A rank-one representation is unique when the first nonzero coordinate of u
// is normalized to one. Enumerate the two factors without any rank routine.
function auditRankOne(q) {
  const size = q**5;
  const vectors = Array.from({length:size}, (_, code) => vertices.map(i => Math.floor(code/q**i)%q));
  let extrema = 0, tested = 0;
  for (const u of vectors) {
    if (u.find(t => t !== 0) !== 1) continue;
    for (let k = 1; k < size; k++) {
      const v = vectors[k];
      tested++;
      let errors = 0;
      for (const [x,y] of pairs) {
        const adjacency = Number(cyclic(x,y));
        if (u[x]*v[y]%q !== adjacency || u[y]*v[x]%q !== adjacency) errors++;
      }
      if (errors < 4) throw Error("Rank-one counterexample");
      if (errors !== 4) continue;
      extrema++;
      const T = vertices.filter(x => u[x] !== 0 && v[x] !== 0);
      if (vertices.some(x => (u[x] === 0) !== (v[x] === 0))) throw Error("Outside support");
      const edges = pairs.filter(([x,y]) => T.includes(x) && T.includes(y) && cyclic(x,y)).length;
      if (!((T.length === 2 && edges === 1) || (T.length === 3 && edges === 2))) throw Error("Support shape");
      if (pairs.some(([x,y]) => u[x]*v[y]%q !== u[y]*v[x]%q)) throw Error("Asymmetric extremizer");
    }
  }
  if (extrema !== 10*(q-1)) throw Error("Rank-one extremizer count");
  return {fieldOrder:q, rankOneMatrices:tested, extrema};
}
console.log(JSON.stringify({rankOneEqualityCases: [2,3,5].map(auditRankOne)}));

// Classify every exact off-diagonal fit independently by Gaussian elimination.
// Include extension fields using t²+t+1, t³+t+1 and t²+1, respectively.
function fieldArithmetic(q) {
  const ext2 = q === 4 || q === 8;
  function add(a,b) {
    if (ext2) return a^b;
    if (q === 9) return (a%3+b%3)%3 + 3*((Math.floor(a/3)+Math.floor(b/3))%3);
    return (a+b)%q;
  }
  function mul(a,b) {
    if (ext2) {
      let u=a, v=b, out=0;
      const polynomial = q === 4 ? 7 : 11;
      while (v) {
        if (v&1) out ^= u;
        u <<= 1;
        if (u&q) u ^= polynomial;
        v >>= 1;
      }
      return out;
    }
    if (q === 9) {
      const x=a%3, y=Math.floor(a/3), z=b%3, w=Math.floor(b/3);
      return (x*z+2*y*w)%3 + 3*((x*w+y*z)%3);
    }
    return a*b%q;
  }
  const elements = Array.from({length:q},(_,i)=>i);
  const neg = elements.map(a=>elements.find(b=>add(a,b)===0));
  const inv = elements.map(a=>elements.find(b=>mul(a,b)===1));
  if (elements.slice(1).some(a=>inv[a]===undefined)) throw Error("Invalid finite field");
  return {add,mul,neg,inv};
}
function exactFits(q) {
  const {add,mul,neg,inv} = fieldArithmetic(q);
  const hist = Array(6).fill(0);
  for(let word=0; word<q**5; word++) {
    const d=vertices.map(i=>Math.floor(word/q**i)%q);
    const matrix=vertices.map(i=>vertices.map(j=>i===j?d[i]:Number(cyclic(i,j))));
    let rank=0;
    for(let col=0; col<5; col++) {
      const p=matrix.findIndex((row,i)=>i>=rank && row[col]!==0);
      if (p<0) continue;
      [matrix[rank],matrix[p]]=[matrix[p],matrix[rank]];
      for(let i=rank+1; i<5; i++) {
        const factor=neg[mul(matrix[i][col],inv[matrix[rank][col]])];
        for(let j=col; j<5; j++) matrix[i][j]=add(matrix[i][j],mul(factor,matrix[rank][j]));
      }
      rank++;
    }
    const [a,b,c]=[d[1],d[2],d[3]];
    const nullityTwo = d[0]===add(mul(b,c),neg[1]) && d[4]===add(mul(a,b),neg[1])
      && mul(mul(a,b),c)===add(add(a,c),1);
    if ((rank===3)!==nullityTwo) throw Error("Cubic rank-three locus mismatch");
    hist[rank]++;
  }
  if (hist[3]!==q**2+1 || hist[4]!==q**4 || hist[5]!==q**5-q**4-q**2-1) {
    throw Error("Zero-error rank distribution mismatch");
  }
  return {fieldOrder:q, rank3:hist[3], rank4:hist[4], rank5:hist[5]};
}
console.log(JSON.stringify({exactFitRanks:[2,3,4,5,7,8,9].map(exactFits)}));

if (process.argv.includes("--check-lean")) {
  const {readFileSync} = await import("node:fs");
  const source = readFileSync(new URL("CycleRigidity.lean", import.meta.url), "utf8");
  for (let n = 1; n <= 3; n++) {
    const start = source.indexOf("private def table" + n + " : Array Nat := #[");
    if (start < 0) throw Error("Missing Lean minor table " + n);
    const a = source.indexOf("#[", start) + 2, b = source.indexOf("]", a);
    const words = source.slice(a,b).split(",").map(word => Number(word.trim()));
    if (words.length !== 1024 || words.some((word,i) => word !== certificates[n-1][i])) {
      throw Error("Mismatched Lean table " + n);
    }
  }
  console.log(JSON.stringify({matchedLeanTableEntries:3072}));
}
