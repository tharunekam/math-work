// Count periodic gaps directly, with both endpoints required to be units.
const primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59];

function popcount(x) {
  x -= (x >>> 1) & 0x55555555;
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function profile(gap, cutoff, r3, r5) {
  const sites = [];
  for (let n = 2; n < gap; n += 2) {
    if (n % 3 !== r3 && n % 5 !== r5) sites.push(n);
  }
  if (sites.length > 30) throw Error('site mask exceeds 30 usable bits');
  const rows = primes.filter(p => p > 5 && p <= cutoff).map(prime => {
    const allowed = [];
    const residueMasks = new Int32Array(prime);
    sites.forEach((n, j) => { residueMasks[n % prime] |= 1 << j; });
    for (let r = 1; r < prime; ++r) {
      if (r !== gap % prime) allowed.push(residueMasks[r]);
    }
    return { prime, allowed };
  });

  // For a subset T of sites, count all choices missing T and both endpoints.
  function inclusion(survivors, free) {
    const active = rows.filter((_, i) => free & (1 << i));
    const large = active.filter(row => 2 * row.prime >= gap);
    const small = active.filter(row => 2 * row.prime < gap);
    const positions = sites.filter((_, j) => survivors & (1 << j));
    const factors = small.map(row => row.allowed.length);
    const seen = small.map(row => {
      const counts = new Int16Array(row.prime);
      counts[0] = counts[gap % row.prime] = 1;
      return counts;
    });
    // Each half has at most seven factors below 60 and fits exactly in a Number.
    const pivot = Math.floor(factors.length / 2);
    const bySize = Array(positions.length + 1).fill(0n);
    const residues = positions.map(n => small.map(row => n % row.prime));
    function enumerate(i, size) {
      if (i === positions.length) {
        let left = 1, right = 1;
        for (let j = 0; j < pivot; ++j) left *= factors[j];
        for (let j = pivot; j < factors.length; ++j) right *= factors[j];
        bySize[size] += BigInt(left) * BigInt(right);
        return;
      }
      enumerate(i + 1, size);
      for (let j = 0; j < small.length; ++j) {
        if (seen[j][residues[i][j]]++ === 0) --factors[j];
      }
      enumerate(i + 1, size + 1);
      for (let j = 0; j < small.length; ++j) {
        if (--seen[j][residues[i][j]] === 0) ++factors[j];
      }
    }
    enumerate(0, 0);
    let sum = 0n;
    for (let k = 0; k < bySize.length; ++k) {
      let term = bySize[k];
      for (const row of large) term *= BigInt(row.allowed.length - k);
      sum += (k % 2 ? -term : term);
    }
    return sum;
  }

  function branch(survivors, free) {
    const needed = popcount(survivors);
    if (needed <= 5) return inclusion(survivors, free);
    let capacity = 0, largest = 0, fewestTies = Infinity, best = -1;
    for (let i = 0; i < rows.length; ++i) {
      if (!(free & (1 << i))) continue;
      let top = 0, ties = 0;
      for (const row of rows[i].allowed) {
        const size = popcount(row & survivors);
        if (size > top) { top = size; ties = 1; }
        else if (size === top) ++ties;
      }
      capacity += top;
      if (top > largest || (top === largest && ties < fewestTies)) {
        best = i; largest = top; fewestTies = ties;
      }
    }
    if (capacity < needed) return 0n;
    if (largest < 2) return inclusion(survivors, free);
    const threshold = needed - capacity + largest;
    const next = free ^ (1 << best);
    let total = 0n, empty = 0;
    for (const row of rows[best].allowed) {
      const hit = row & survivors;
      if (popcount(hit) < threshold) continue;
      if (hit) total += branch(survivors & ~hit, next);
      else ++empty;
    }
    if (empty) total += BigInt(empty) * branch(survivors, next);
    return total;
  }
  const survivors = (1 << sites.length) - 1;
  const free = (1 << rows.length) - 1;
  return sites.length <= 19 ? inclusion(survivors, free) : branch(survivors, free);
}

function gapCount(cutoff, gap) {
  let count = 0n;
  for (let r3 = 1; r3 < 3; ++r3) {
    if (r3 === gap % 3) continue;
    for (let r5 = 1; r5 < 5; ++r5) {
      if (r5 !== gap % 5) count += profile(gap, cutoff, r3, r5);
    }
  }
  return count;
}

const cutoffs = [[31,58],[37,66],[41,74],[43,90],[47,100],[53,106],[59,118]];
const output = {};
for (const [p, last] of cutoffs) {
  const factors = primes.filter(q => q <= p);
  const period = factors.reduce((n, q) => n * BigInt(q), 1n);
  const phi = factors.reduce((n, q) => n * BigInt(q - 1), 1n);
  let count = 0n, width = 0n;
  const gaps = {};
  for (let g = 2; g <= last; g += 2) {
    const n = gapCount(p, g);
    gaps[g] = n.toString();
    count += n;
    width += BigInt(g) * n;
  }
  if (count !== phi || width !== period) throw Error(`incomplete period at ${p}`);
  output[p] = {period: period.toString(), phi: phi.toString(), gaps};
}
process.stdout.write(JSON.stringify(output, null, 2) + '\n');
