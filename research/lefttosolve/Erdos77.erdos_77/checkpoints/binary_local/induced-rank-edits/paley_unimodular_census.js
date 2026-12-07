// Exact principal-subset census for disjoint unimodular minors in Paley(17).
// Run with Node.js. No packages or external data are required.

function runCensus() {
  const n = 17;
  const limit = 1 << n;
  const residues = new Set(Array.from({length: n - 1}, (_, i) => (i + 1) ** 2 % n));
  const vertices = Array.from({length: n}, (_, i) => i);
  const permutations = [...residues].flatMap(a => vertices.map(b =>
    vertices.map(x => (a * x + b) % n)));
  const adj = vertices.map(x => vertices.map(y => Number(residues.has((x - y + n) % n))));
  const pop = new Uint8Array(limit);
  for (let mask = 1; mask < limit; mask++) {
    pop[mask] = pop[mask >>> 1] + (mask & 1);
  }
  const indices = mask => vertices.filter(i => (mask >>> i) & 1);
  const image = (subset, p) => subset.reduce((s, i) => s | (1 << p[i]), 0);

  // Fraction-free elimination and signed subset expansion are independent
  // exact integer computations of the same determinant.
  function bareiss(input) {
    const a = input.map(row => row.map(BigInt));
    let sign = 1n, divisor = 1n;
    for (let col = 0; col < a.length - 1; col++) {
      let pivot = col;
      while (pivot < a.length && a[pivot][col] === 0n) pivot++;
      if (pivot === a.length) return 0n;
      if (pivot !== col) {
        [a[pivot], a[col]] = [a[col], a[pivot]];
        sign = -sign;
      }
      const v = a[col][col];
      for (let i = col + 1; i < a.length; i++) {
        for (let j = col + 1; j < a.length; j++) {
          const num = a[i][j] * v - a[i][col] * a[col][j];
          if (num % divisor !== 0n) throw Error('Nonintegral Bareiss update');
          a[i][j] = num / divisor;
        }
      }
      divisor = v;
    }
    return sign * a[a.length - 1][a.length - 1];
  }

  function expansion(a) {
    const k = a.length;
    const sums = Array(1 << k).fill(0n);
    sums[0] = 1n;
    for (let mask = 1; mask < sums.length; mask++) {
      const row = pop[mask] - 1;
      for (let c = 0; c < k; c++) {
        if (!((mask >>> c) & 1) || a[row][c] === 0) continue;
        const term = sums[mask ^ (1 << c)] * BigInt(a[row][c]);
        sums[mask] += (pop[mask >>> (c + 1)] & 1) ? -term : term;
      }
    }
    return sums[sums.length - 1];
  }

  function determinant(a) {
    const left = bareiss(a), right = expansion(a);
    if (left !== right) throw Error('Determinant disagreement');
    return left;
  }

  for (const p of permutations) {
    if (new Set(p).size !== n) throw Error('Nonpermutation');
    for (const x of vertices) for (const y of vertices) {
      if (adj[p[x]][p[y]] !== adj[x][y]) throw Error('Invalid automorphism');
    }
  }

  const profile = [];
  for (let t = 1; 2 * t <= n; t++) {
    const used = new Uint8Array(limit);
    const minimal = new Uint8Array(limit);
    let rowOrbits = 0, pairs = 0, checkedDeterminants = 0, witness = null;
    for (let rm = 1; rm < limit; rm++) {
      if (pop[rm] !== t || used[rm]) continue;
      const rows = indices(rm);
      for (const p of permutations) used[image(rows, p)] = 1;
      rowOrbits++;
      const complement = (limit - 1) ^ rm;
      for (let cm = complement; cm; cm = (cm - 1) & complement) {
        if (pop[cm] !== t) continue;
        pairs++;
        if (minimal[rm | cm]) continue;
        const cols = indices(cm);
        const value = determinant(rows.map(x => cols.map(y => adj[x][y])));
        checkedDeterminants++;
        if (value !== 1n && value !== -1n) continue;
        if (witness === null) witness = {rows, cols, determinant: Number(value)};
        for (const p of permutations) minimal[image(rows.concat(cols), p)] = 1;
      }
    }

    const contains = minimal.slice();
    for (const v of vertices) {
      for (let mask = 0; mask < limit; mask++) {
        if ((mask >>> v) & 1) contains[mask] |= contains[mask ^ (1 << v)];
      }
    }
    const histogram = Array(n + 1).fill(0);
    let largest = 0;
    for (let mask = 0; mask < limit; mask++) {
      if (contains[mask]) continue;
      histogram[pop[mask]]++;
      if (pop[mask] > pop[largest]) largest = mask;
    }
    profile.push({order:t, row_orbits:rowOrbits, tested_representative_pairs:pairs,
      dual_checked_determinants:checkedDeterminants,
      minimal_supports:minimal.reduce((a,b) => a + b, 0),
      max_avoiding:pop[largest], avoiding_example:indices(largest),
      avoiding_histogram:histogram, unimodular_witness:witness});
  }

  const w = profile[7].unimodular_witness;
  const a = w.rows.map(i => w.cols.map(j => adj[i][j]));
  const det = determinant(a);
  const inverse = a.map((_, i) => a.map((__, j) => {
    const minor = a.filter((_, r) => r !== j).map(row => row.filter((_, c) => c !== i));
    const cofactor = determinant(minor) * ((i+j)%2 ? -1n : 1n);
    return Number(cofactor / det);
  }));
  for (let i=0; i<8; i++) for (let j=0; j<8; j++) {
    const sum = a[i].reduce((v, x, k) => v + x * inverse[k][j], 0);
    if (sum !== Number(i===j)) throw Error('Invalid integral inverse');
  }

  const bitRows = adj.map(row => row.reduce((v,x,i) => v | (x<<i), 0));
  const echelon = bitRows.slice();
  let binaryRank = 0;
  for (let c=0; c<n; c++) {
    let p=binaryRank;
    while (p<n && !((echelon[p]>>>c)&1)) p++;
    if (p===n) continue;
    [echelon[p],echelon[binaryRank]]=[echelon[binaryRank],echelon[p]];
    for (let i=binaryRank+1; i<n; i++) {
      if ((echelon[i]>>>c)&1) echelon[i] ^= echelon[binaryRank];
    }
    binaryRank++;
  }
  return {graph:'Paley(17)', subset_order:'bit i is vertex i', vertex_subsets:limit,
    automorphisms:permutations.length, profile,
    punctured_eight:{...w,omitted:vertices.filter(i=>!w.rows.includes(i)&&!w.cols.includes(i)),
      submatrix:a,integral_inverse:inverse},binary_rank:binaryRank,binary_rows:bitRows};
}

console.log(JSON.stringify(runCensus(), null, 2));
