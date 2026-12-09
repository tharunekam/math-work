export function countFromThreeLines() {
  const choose = (n, k) => {
    let val = 1; for (let j = 1; j <= k; j++) val = val * (n - j + 1) / j;
    return val;
  };
  const factorial = [1];
  for (let i = 1; i <= 12; i++) factorial.push(factorial[i - 1] * i);
  const pop = Array.from({length: 4096}, (_, m) => {
    let c = 0; for (; m; m &= m - 1) c++; return c;
  });
  const anchors = new Map();
  const permutations = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const charge = s => (s * (s - 1)) / 2 - 1;
  // The four internal Venn cells are determined by the three pair-only cells and the common cell.
  // Choose them exactly, then the three side lengths determine the singleton cells.
  for (let common = 0; common <= 1; common++)
  for (let ab = 0; ab <= 1 - common; ab++)
  for (let ac = 0; ac <= 1 - common; ac++)
  for (let bc = 0; bc <= 1 - common; bc++)
  for (let a = 3; a <= 5; a++)
  for (let b = 3; b <= 5; b++)
  for (let c = 3; c <= 5; c++) {
    const cells = [0,a-ab-ac-common,b-ab-bc-common,ab,c-ac-bc-common,ac,bc,common];
    cells[0] = 12 - cells.reduce((x, y) => x + y, 0);
    if (Math.min(...cells) < 0 || charge(a) + charge(b) + charge(c) > 23) continue;
    const keys = permutations.map(pi => {
      const reordered = Array(8);
      for (let x = 0; x < 8; x++) {
        const y = pi.reduce((v, i, j) => v | (((x >>> i) & 1) << j), 0);
        reordered[y] = cells[x];
      }
      return String.fromCharCode(...reordered);
    });
    const best = [...keys].sort()[0];
    if (anchors.has(best)) continue;
    const rowAutomorphisms = keys.filter(k => k === best).length;
    const aut = cells.reduce((n, x) => n * factorial[x], rowAutomorphisms);
    if (factorial[12] % aut !== 0) throw new Error("bad orbit size");
    const rows = [0,0,0];
    let v = 0;
    for (let type = 1; type < 8; type++) {
      for (let j = 0; j < cells[type]; j++, v++) {
        for (let i = 0; i < 3; i++) if (type & (1 << i)) rows[i] |= (1 << v);
      }
    }
    anchors.set(best, {rows, labeled: factorial[12] / aut});
  }
  const all = Array.from({length: 4096}, (_, m) => m).filter(m => pop[m] >= 3 && pop[m] <= 5);
  const pack = (t, q, f, s) => ((t * 7 + q) * 7 + f) * 13 + s;
  const marked = new Float64Array(7 * 7 * 7 * 13);
  const roots = [...anchors.values()];
  let physicalCompletions = [0,0,0];
  for (const {rows, labeled} of roots) {
    const oldCost = rows.reduce((a, m) => a + charge(pop[m]), 0);
    const oldSupport = rows.reduce((x, y) => x | y, 0);
    const sizes = rows.map(m => pop[m]);
    const base = pack(sizes.filter(v => v === 3).length, sizes.filter(v => v === 4).length,
                      sizes.filter(v => v === 5).length, 0);
    const candidates = all.filter(m => oldCost + charge(pop[m]) <= 23 && rows.every(r => pop[r & m] <= 1));
    const words = Math.ceil(candidates.length / 32);
    const deltas = candidates.map(m => pop[m] === 3 ? pack(1,0,0,0) :
                                      pop[m] === 4 ? pack(0,1,0,0) : pack(0,0,1,0));
    const costs = candidates.map(m => charge(pop[m]));
    const allowed = candidates.map(m => {
      const vec = new Uint32Array(words);
      candidates.forEach((q, j) => {if (pop[m & q] <= 1) vec[j >>> 5] |= (1 << (j & 31));});
      return vec;
    });
    const levels = Array.from({length: 3}, () => new Uint32Array(words));
    for (let i = 0; i < candidates.length; i++) levels[0][i >>> 5] |= (1 << (i & 31));
    function visit(depth, firstWord, oldCharge, support, profile) {
      const available = levels[depth];
      for (let word = firstWord; word < words; word++) {
        while (available[word]) {
          const one = available[word] & -available[word];
          available[word] ^= one;
          const i = word * 32 + 31 - Math.clz32(one), cost = oldCharge + costs[i];
          if (cost > 23) continue;
          const occupied = support | candidates[i], updated = profile + deltas[i];
          marked[updated + pop[occupied]] += labeled;
          physicalCompletions[depth]++;
          if (depth === 2 || cost + 2 > 23) continue;
          const child = levels[depth + 1], compatible = allowed[i];
          for (let j = word; j < words; j++) child[j] = available[j] & compatible[j];
          visit(depth + 1, word, cost, occupied, updated);
        }
      }
    }
    visit(0, 0, oldCost, oldSupport, base);
  }
  const levels = [4,5,6].map(rank => {
    const byProfileAndSupport = {};
    let labeledFamilies = 0;
    for (let t = 0; t <= rank; t++) for (let q = 0; t + q <= rank; q++) {
      const f = rank - t - q;
      for (let s = 0; s <= 12; s++) {
        const sum = marked[pack(t,q,f,s)];
        if (sum === 0) continue;
        const count = sum / choose(rank, 3);
        if (!Number.isSafeInteger(count)) throw new Error("nonintegral incidence quotient");
        labeledFamilies += count;
        byProfileAndSupport[[t,q,f,s].join(",")] = count;
      }
    }
    return {rank, physicalCompletionsVisited: physicalCompletions[rank - 4], labeledFamilies, byProfileAndSupport};
  });
  return {threeLineAnchorClasses: anchors.size,
          labeledThreeLineFamilies: roots.reduce((a, g) => a + g.labeled, 0), levels};
}
