// Select independent binary comparison rows and expand their complex determinant. Each nonzero term is a signed spanning-tree contribution.
const audit = function audit() {
  const patch = [];
  for (let i = -2; i <= 2; i++)
    for (let j = -2; j <= 2; j++)
      if (Math.max(Math.abs(i), Math.abs(j), Math.abs(i - j)) <= 2) patch.push([i, j]);
  const mult = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c - b * d];
  const nextRandom = () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return seed
  };
  let seed = 29403941,
    configCount = 0,
    full = 0,
    rareOne = 0,
    choices = 0,
    treeTerms = 0,
    maxWeight = 0,
    nonconstant = 0;
  const histogram = {};
  let example = null;

  function check(s) {
    const n = s.length,
      D = new Map(),
      pivotRows = Array(n).fill(0),
      rows = [];
    for (let i = 1; i < n; i++)
      for (let j = 0; j < i; j++) {
        const a = s[i][0] - s[j][0],
          b = s[i][1] - s[j][1],
          N = a * a - a * b + b * b,
          representative = D.get(N);
        if (!representative) {
          D.set(N, {
            i,
            j,
            a,
            b,
            n: 1
          });
          continue
        }
        representative.n++;
        // Delete the base column and eliminate over the two-element field.
        let v = ((1 << i) ^ (1 << j) ^ (1 << representative.i) ^ (1 << representative.j)) >> 1;
        for (let k = n - 2; k >= 0; k--)
          if ((v >> k) & 1) {
            if (pivotRows[k]) v ^= pivotRows[k];
            else {
              pivotRows[k] = v;
              const [c, d] = mult([a, b], [representative.a - representative.b, -representative.b]);
              rows.push([i, j, representative.i, representative.j, -c, -d, N]);
              break
            }
          }
      }
    configCount++;
    const R = [...D.values()].filter(r => r.n <= n).length;
    if (R === 1) {
      rareOne++;
      if (rows.length !== n - 1) throw Error('one-rare parity coloring')
    }
    if (rows.length !== n - 1) {
      nonconstant++;
      return
    }
    full++;
    let w = 0,
      determinantSum = [0n, 0n];
    for (let mask = 0; mask < 1 << (n - 1); mask++) {
      choices++;
      const links = Array.from({
        length: n
      }, () => []);
      const factor = [];
      for (let h = 0; h < rows.length; h++) {
        const [a, b, c, d, x, y, N] = rows[h], use = (mask >> h) & 1, i = use ? c : a, j = use ?
          d : b;
        links[i].push([j, h, -1]);
        links[j].push([i, h, 1]);
        factor.push(use ? [BigInt(x), BigInt(y)] : [BigInt(N), 0n])
      }
      const queue = [0],
        seen = new Set(queue),
        childColumns = [],
        signs = [];
      for (let k = 0; k < queue.length; k++)
        for (const [v, h, t] of links[queue[k]])
          if (!seen.has(v)) {
            queue.push(v);
            seen.add(v);
            childColumns[h] = v - 1;
            signs[h] = t
          }
      if (queue.length < n) continue;
      // The permutation of child columns accounts for the remaining determinant sign.
      let sign = signs.reduce((a, b) => a * b, 1);
      for (let i = 0; i < childColumns.length; i++)
        for (let j = 0; j < i; j++)
          if (childColumns[j] > childColumns[i]) sign = -sign;
      let v = [BigInt(sign), 0n];
      for (const t of factor) v = mult(v, t);
      determinantSum[0] += v[0];
      determinantSum[1] += v[1];
      w++
    }
    if (determinantSum.some(x => x !== 0n) || w % 2 !== 1 || w < 3 || w > 2 ** (n - 1) - 1) throw Error(
      'tree determinant certificate');
    treeTerms += w;
    maxWeight = Math.max(maxWeight, w);
    histogram[w] = (histogram[w] || 0) + 1;
    if (!example && R === 1 && n === 4) example = {
      sites: s,
      rows,
      weight: w
    }
  }
  for (let i = 0; i < patch.length; i++)
    for (let j = 0; j < i; j++)
      for (let k = 0; k < j; k++) {
        check([patch[i], patch[j], patch[k]]);
        for (let l = 0; l < k; l++) check([patch[i], patch[j], patch[k], patch[l]])
      }
  for (let i = 0; i < 3600; i++) {
    const n = 5 + nextRandom() % 5,
      sample = new Set();
    while (sample.size < n) sample.add(nextRandom() % patch.length);
    check([...sample].map(j => patch[j]))
  }
  return {
    points: patch.length,
    configurations: configCount,
    full_binary_rank: full,
    nonconstant_parity: nonconstant,
    one_rare: rareOne,
    determinant_choices: choices,
    nonzero_signed_tree_terms: treeTerms,
    largest_odd_vanishing_sum: maxWeight,
    weight_histogram: histogram,
    four_site_example: example
  }
};
console.log(JSON.stringify(audit(), null, 2));
