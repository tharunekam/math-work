/** Search for a compatible right half of the requested population. */
export function makeRightSearch(cap, rank, initialBans) {
  const unit = 2 ** 32, tile = 2 ** 20;
  const powers = Array.from({length: 46}, (_, i) => 2 ** i);
  const rules = Array.from({length: 45}, (_, j) => {
    const result = [];
    for (let d = 1; 2 * d <= 45 + j && j + d < 45; d++) {
      let lowLeft = 0, highLeft = 0, lowRight = 0, highRight = 0;
      for (const point of [45 + j - d, 45 + j - 2 * d]) {
        if (point < 32) lowLeft |= 1 << point;
        else if (point < 45) highLeft |= 1 << (point - 32);
        else if (point < 77) lowRight |= 1 << (point - 45);
        else highRight |= 1 << (point - 77);
      }
      result.push([lowLeft, highLeft, lowRight, highRight,
        j + d < 32 ? 1 << (j + d) : 0, j + d >= 32 ? 1 << (j + d - 32) : 0]);
    }
    return result;
  });
  function fits(p, lo, hi, need) {
    const n = 45 - p;
    if (cap[n] < need) return false;
    const free = Math.floor(((~lo >>> 0) + unit * ((~hi) & 8191)) / powers[p]);
    const lower = rank[free & (tile - 1)];
    if (n <= 20) return lower >= need;
    const rest = Math.floor(free / tile);
    if (lower + rank[rest & (tile - 1)] + (n > 40 ? rank[Math.floor(rest / tile)] : 0) < need) return false;
    const offset = powers[n - 20];
    const last = rank[Math.floor(free / offset)], first = free % offset;
    if (n <= 40) return last + rank[first] >= need;
    const start = powers[n - 40];
    return last + rank[Math.floor(first / start)] + rank[first % start] >= need;
  }
  return function search(word, budget, population = 20) {
    const leftLo = word | 0, leftHi = Math.floor(word / unit);
    const active = rules.map(list => list.filter(t => (leftLo & t[0]) === t[0] && (leftHi & t[1]) === t[1]));
    let nodes = 0, witness = null, limited = false;
    function visit(p, lo, hi, banLo, banHi, need) {
      if (++nodes > budget) { limited = true; return true; }
      if (need === 0) { witness = (lo >>> 0) + unit * hi; return true; }
      if (!fits(p, banLo, banHi, need)) return false;
      if (!(p < 32 ? (banLo & (1 << p)) : (banHi & (1 << (p - 32))))) {
        let l = banLo, h = banHi;
        for (const t of active[p]) {
          if ((lo & t[2]) === t[2] && (hi & t[3]) === t[3]) { l |= t[4]; h |= t[5]; }
        }
        if (visit(p + 1, p < 32 ? lo | (1 << p) : lo, p >= 32 ? hi | (1 << (p - 32)) : hi,
                  l, h, need - 1)) return true;
      }
      return visit(p + 1, lo, hi, banLo, banHi, need);
    }
    visit(0, 0, 0, initialBans(word), 0, population);
    if (witness !== null) {
      const all = BigInt(word) | (BigInt(witness) << 45n);
      if (witness.toString(2).split('1').length - 1 !== population) throw Error('wrong right witness size');
      for (let d = 1n; 3n * d < 90n; d++)
        if (all & (all >> d) & (all >> (2n*d)) & (all >> (3n*d))) throw Error('invalid right witness');
    }
    return {witness, nodes, limited};
  };
}

