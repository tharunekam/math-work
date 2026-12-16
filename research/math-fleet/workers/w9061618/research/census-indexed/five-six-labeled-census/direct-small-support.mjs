export function directCounts(n) {
  const size = Array.from({length: 1 << n}, (_, x) => {
    let count = 0; for (; x; x &= x - 1) count++; return count;
  });
  const lines = Array.from({length: 1 << n}, (_, x) => x).filter(x => size[x] >= 3 && size[x] <= 5);
  const charge = lines.map(x => size[x] * (size[x] - 1) / 2 - 1);
  const words = Math.ceil(lines.length / 32);
  const allowed = lines.map(x => {
    const row = new Uint32Array(words);
    lines.forEach((y, i) => {if (size[x & y] <= 1) row[i >>> 5] |= (1 << (i & 31));});
    return row;
  });
  const levels = Array.from({length: 6}, () => new Uint32Array(words));
  for (let i = 0; i < lines.length; i++) levels[0][i >>> 5] |= (1 << (i & 31));
  const counts = Array.from({length: 7}, () => Array(n + 1).fill(0));
  function visit(depth, firstWord, cost, support) {
    const available = levels[depth];
    for (let word = firstWord; word < words; word++) {
      while (available[word]) {
        const one = available[word] & -available[word];
        available[word] ^= one;
        const i = word * 32 + 31 - Math.clz32(one);
        const nextCost = cost + charge[i];
        if (nextCost > 23) continue;
        const used = support | lines[i];
        counts[depth + 1][size[used]]++;
        if (depth + 1 === 6 || nextCost + 2 > 23) continue;
        const child = levels[depth + 1], compatibility = allowed[i];
        for (let j = word; j < words; j++) child[j] = available[j] & compatibility[j];
        visit(depth + 1, word, nextCost, used);
      }
    }
  }
  visit(0, 0, 0, 0);
  return counts;
}
