// An exhaustive integer obstruction for the first three hits of 13--15 prime rows.
// Run with Node.js, with no packages: node verify.mjs
const field = 1000003;

function expect(condition, message) {
  if (!condition) throw new Error(message);
}

function mod(value) {
  const residue = value % field;
  return residue < 0 ? residue + field : residue;
}

const inverses = new Uint32Array(field);
inverses[1] = 1;
for (let n = 2; n < field; n++) {
  inverses[n] = field - Math.floor(field / n) * inverses[field % n] % field;
}

// Coordinates are the linear forms giving the sites in a basis of the kernel.
// Impose x_u + x_v = 2*x_mid. Return null if two site forms become identical.
function impose(coordinates, [u, v, mid]) {
  const dimension = coordinates[0].length;
  const equation = new Float64Array(dimension);
  let pivot = -1;
  for (let j = 0; j < dimension; j++) {
    equation[j] = mod(coordinates[u][j] + coordinates[v][j] - 2 * coordinates[mid][j]);
    if (equation[j]) pivot = j;
  }
  if (pivot < 0) return coordinates;
  const scale = inverses[equation[pivot]];
  for (let j = 0; j < dimension; j++) equation[j] = mod(equation[j] * scale);

  const reduced = [];
  const sites = new Set();
  for (const old of coordinates) {
    const next = new Float64Array(dimension - 1);
    for (let j = 0; j < dimension; j++) {
      if (j !== pivot) next[j - Number(j > pivot)] = mod(old[j] - old[pivot] * equation[j]);
    }
    const key = String(next);
    if (sites.has(key)) return null;
    sites.add(key);
    reduced.push(next);
  }
  return reduced;
}

// Every pair of prime differences is distinct up to sign.
function differencesAreDistinct(coordinates, triples) {
  const seen = new Set();
  for (const [end, , mid] of triples) {
    const start = coordinates[mid];
    const finish = coordinates[end];
    const difference = new Float64Array(start.length);
    let last = -1;
    for (let j = 0; j < start.length; j++) {
      difference[j] = mod(finish[j] - start[j]);
      if (difference[j]) last = j;
    }
    if (last < 0) return false;
    if (difference[last] > field / 2) {
      for (let j = 0; j < difference.length; j++) difference[j] = mod(-difference[j]);
    }
    const key = String(difference);
    if (seen.has(key)) return false;
    seen.add(key);
  }
  return true;
}

function degreePartitions(count, maximum, total, prefix = [], out = []) {
  if (!count) {
    if (total === 0) out.push(prefix);
    return out;
  }
  for (let d = Math.min(maximum, total-count+1); d * count >= total; d--) {
    degreePartitions(count-1, d, total-d, [...prefix, d], out);
  }
  return out;
}

// The first A-site matches B_j to C_j for j<L. Other rows are partial
// injective functions from B to C which avoid those occupied pairs.
function matchingOptions(B, C, L, size) {
  const options = [];
  function visit(j, left, pairs, usedColumns, occupied) {
    if (!left) {
      options.push({pairs, occupied});
      return;
    }
    if (B-j < left) return;
    visit(j+1, left, pairs, usedColumns, occupied);
    for (let k = 0; k < C; k++) {
      if ((j === k && j < L) || ((usedColumns >> k) & 1)) continue;
      visit(j+1, left-1, [...pairs, [j,k]], usedColumns | (1 << k),
        occupied | (1n << BigInt(j*C+k)));
    }
  }
  visit(0, size, [], 0, 0n);
  return options;
}

function parityMasks(A, B, C, degrees) {
  const masks = [];
  const L = degrees[0];
  // Flip all parities so A_0 is even. Reorder its matched pairs by type
  // (odd,even), (even,odd), (odd,odd). These are all allowed pair types.
  for (let oe = 0; oe <= L; oe++) for (let eo = 0; oe+eo <= L; eo++) {
    for (let otherA = 0; otherA < 2**(A-1); otherA++) {
      let ordered = true;
      for (let i = 2; i < A; i++) {
        if (degrees[i] === degrees[i-1] &&
            ((otherA >> (i-1)) & 1) < ((otherA >> (i-2)) & 1)) ordered = false;
      }
      if (!ordered) continue;
      // Unused B and C vertices can also be reordered within each class.
      for (let oddB = 0; oddB <= B-L; oddB++) for (let oddC = 0; oddC <= C-L; oddC++) {
        let mask = otherA << 1;
        for (let j = 0; j < L; j++) {
          if (j < oe || j >= oe+eo) mask |= 1 << (A+j);
          if (j >= oe) mask |= 1 << (A+B+j);
        }
        for (let j = L; j < L+oddB; j++) mask |= 1 << (A+j);
        for (let j = L; j < L+oddC; j++) mask |= 1 << (A+B+j);
        masks.push(mask);
      }
    }
  }
  return masks;
}

function orient(triples, mask) {
  const oriented = [];
  for (const triple of triples) {
    const parity = triple.map(v => (mask >> v) & 1);
    const count = parity[0] + parity[1] + parity[2];
    if (count === 0 || count === 3) return null;
    const mid = parity.indexOf(count === 1 ? 1 : 0);
    oriented.push([triple[(mid+1)%3], triple[(mid+2)%3], triple[mid]]);
  }
  return oriented;
}

function verifyPattern(A, B, C, degrees) {
  const V = A+B+C;
  const L = degrees[0];
  const first = Array.from({length:L}, (_,j) => [0,A+j,A+B+j]);
  const options = new Map();
  for (const d of new Set(degrees.slice(1))) options.set(d, matchingOptions(B,C,L,d));
  let survivors = 0;
  const masks = parityMasks(A,B,C,degrees);
  for (const mask of masks) {
    let coordinates = Array.from({length:V}, (_,i) =>
      Float64Array.from({length:V}, (_,j) => Number(i === j)));
    const initial = orient(first,mask);
    for (const triple of initial) coordinates = impose(coordinates,triple);

    const rows = degrees.map((degree,a) => {
      if (a === 0) return [];
      const compatible = [];
      for (const {pairs,occupied} of options.get(degree)) {
        const triples = orient(pairs.map(([j,k]) => [a,A+j,A+B+k]), mask);
        if (triples) compatible.push({triples,occupied});
      }
      return compatible;
    });

    function extend(a, used, sites, progressions, previousIndex) {
      if (a === A) {
        survivors++;
        return;
      }
      // Lexicographically order interchangeable A rows of equal degree and parity.
      const same = a > 1 && degrees[a] === degrees[a-1] &&
        (((mask >> a) ^ (mask >> (a-1))) & 1) === 0;
      for (let i = same ? previousIndex+1 : 0; i < rows[a].length; i++) {
        const {triples,occupied} = rows[a][i];
        if (used & occupied) continue;
        let next = sites;
        for (const triple of triples) {
          next = impose(next,triple);
          if (!next) break;
        }
        if (!next) continue;
        const accumulated = [...progressions, ...triples];
        if (differencesAreDistinct(next,accumulated))
          extend(a+1, used|occupied, next, accumulated, i);
      }
    }
    extend(1, 0n, coordinates, initial, -1);
  }
  return {masks:masks.length, survivors};
}

function verifyCounts() {
  // Check primality using trial division. Bounds below certify all modular rank tests.
  for (let divisor = 2; divisor*divisor <= field; divisor++)
    expect(field % divisor !== 0, "Composite field modulus");
  const summary = [];
  for (const t of [13,14,15]) {
    const V = t-1;
    expect(6**((V-1)/2) < field, "Insufficient modulus for Hadamard bound");
    let patterns = 0, masks = 0, survivors = 0;
    for (let A = 1; 3*A <= V; A++) for (let B = A; A+2*B <= V; B++) {
      const C = V-A-B;
      if (A*B < t) continue;
      for (const degrees of degreePartitions(A,B,t)) {
        const result = verifyPattern(A,B,C,degrees);
        patterns++;
        masks += result.masks;
        survivors += result.survivors;
      }
    }
    expect(survivors === 0, "A potential configuration survived at t=" + t);
    summary.push({t,patterns,masks,survivors});
  }
  return summary;
}

console.log(JSON.stringify(verifyCounts()));
