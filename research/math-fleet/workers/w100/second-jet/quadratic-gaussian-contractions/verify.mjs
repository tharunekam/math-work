// Verify the four Gaussian contractions in dimension three with integer arithmetic.
// Each entry lists the ordered spatial pair, ordered cubic triple, and coefficient.
const tensors = [{"entries":[[0,0,1,1,1,1],[0,1,1,1,1,-1]],"expected":[36,468,120,3384]},{"entries":[[0,0,0,0,0,3],[0,0,0,1,1,1],[0,0,0,2,2,1],[0,1,0,0,1,1],[0,1,1,1,1,3],[0,1,1,2,2,1],[0,2,0,0,2,1],[0,2,1,1,2,1],[0,2,2,2,2,3],[1,1,0,0,0,-3],[1,1,0,1,1,-1],[1,1,0,2,2,-1],[2,2,0,0,0,-3],[2,2,0,1,1,-1],[2,2,0,2,2,-1]],"expected":[-650,-13230,-2450,-92610]},{"entries":[[0,0,0,0,1,1],[2,2,1,1,1,-1]],"expected":[68,1084,196,6660]},{"entries":[[0,0,0,0,0,1],[0,0,1,1,1,-1]],"expected":[54,1386,234,9882]},{"entries":[[0,0,1,1,1,-1],[0,1,0,2,2,-1]],"expected":[94,1018,118,3510]}];
const positiveWeights = [178065n, 30717n, 8010n, 216505n, 14040n];

function assert(condition, message) {
  if (!condition) throw Error(message);
}

function pairings(indices) {
  if (indices.length === 0) return 1n;
  const [first, ...rest] = indices;
  let sum = 0n;
  for (let j = 0; j < rest.length; j++) {
    if (first === rest[j]) sum += pairings(rest.slice(0,j).concat(rest.slice(j+1)));
  }
  return sum;
}

function moment(indices) {
  const counts = [0, 0, 0];
  for (const i of indices) counts[i]++;
  let product = 1n;
  for (const count of counts) {
    if (count % 2) product = 0n;
    for (let j = count - 1; j > 0; j -= 2) product *= BigInt(j);
  }
  assert(product === pairings(indices), "Gaussian moment mismatch");
  return product;
}

const weightCache = new Map();
function weights(out, x, v) {
  const key = [out, x.slice().sort().join(""), v.slice().sort().join("")].join("|");
  if (weightCache.has(key)) return weightCache.get(key);
  const row = [moment([...x,out])*moment(v), 0n, 0n, 0n];
  for (let p = 0; p < 3; p++) {
    row[2] += moment([...x,p]) * moment([...v,out,p]);
    for (let q = 0; q < 3; q++) {
      row[1] += moment([...x,out,p,q]) * moment([...v,p,q]);
      for (let r = 0; r < 3; r++)
        row[3] += moment([...x,p,q,r]) * moment([...v,out,p,q,r]);
    }
  }
  weightCache.set(key, row);
  return row;
}

function expansion(tensor) {
  const nonzero = [];
  for (const [a,b,i,j,k,value] of tensor.entries) {
    const indices = [a,b,i,j,k];
    assert(indices.every(x => Number.isInteger(x) && x >= 0 && x < 3), "Invalid tensor index");
    assert(a <= b && i <= j && j <= k && value !== 0, "Invalid tensor component");
    const pairs = a === b ? [[a,b]] : [[a,b],[b,a]];
    const triples = new Set([i+""+j+k, i+""+k+j, j+""+i+k, j+""+k+i, k+""+i+j, k+""+j+i]);
    for (const spatial of pairs)
      for (const triple of triples)
        nonzero.push({spatial, cubic: Array.from(triple, Number), value: BigInt(value)});
  }
  assert(new Set(nonzero.map(t => [...t.spatial,...t.cubic].join(","))).size === nonzero.length,
    "Repeated tensor component");
  return nonzero;
}

function contractions(tensor) {
  const terms = expansion(tensor), sums = [0n,0n,0n,0n];
  function add(out, x, v, scale) {
    const row = weights(out, x, v);
    for (let k = 0; k < sums.length; k++) sums[k] += scale * row[k];
  }
  for (const outer of terms) {
    const [a,b] = outer.spatial, [i,j,k] = outer.cubic;
    for (const inner of terms) {
      const [c,e] = inner.spatial, [s,l,m] = inner.cubic;
      const coefficient = outer.value * inner.value;
      if (k === s) {
        add(i,[a,b,c],[j,e,l,m],4n*coefficient);
        add(i,[a,c,e],[b,j,l,m],-8n*coefficient);
      }
      if (b === s) add(i,[a,c,e],[j,k,l,m],10n*coefficient);
    }
  }
  assert(sums.every((v,j) => v === BigInt(tensor.expected[j])), "Contraction mismatch");
  return sums;
}

function determinant(matrix) {
  if (matrix.length === 1) return matrix[0][0];
  return matrix[0].reduce((sum, entry, column) => {
    const minor = matrix.slice(1).map(row => row.filter((_, j) => j !== column));
    return sum + (column % 2 ? -1n : 1n) * entry * determinant(minor);
  },0n);
}

function verify() {
  const columns = tensors.map(contractions);
  const totals = [0,1,2,3].map(j => columns.reduce((sum,col,i) => sum+positiveWeights[i]*col[j],0n));
  assert(positiveWeights.every(v => v > 0n) && totals.every(v => v === 0n), "Positive relation failed");
  const minor = determinant(columns.slice(0,4));
  assert(minor === -258785280n, "Independence minor failed");
  return {
    result: "passed", dimension: 3, tensorParameters: 60,
    witnessContractions: columns.map(row => row.map(Number)),
    positiveCoefficients: positiveWeights.map(Number), weightedSums: totals.map(Number),
    independentMinor: minor.toString()
  };
}

const result = verify();
if (typeof process !== "undefined") console.log(JSON.stringify(result,null,2));
