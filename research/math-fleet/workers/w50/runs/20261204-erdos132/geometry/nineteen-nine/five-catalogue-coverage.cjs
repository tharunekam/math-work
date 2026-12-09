'use strict';

function build(catalogue, certificates) {
  const pairs = [];
  for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) pairs.push([i, j]);
  function permutations(n) {
    if (n === 0) return [[]];
    return permutations(n - 1).flatMap(row => Array.from({length: n}, (_, i) =>
      [...row.slice(0, i), n - 1, ...row.slice(i)]));
  }
  const orders = permutations(5);
  const targets = catalogue.patterns.map((word, index) => ({kind: 'kept', index, word}))
    .concat(certificates.slice(1).map((record, index) => ({
      kind: 'excluded', index: index + 1, word: Array.from(record.word, Number)})));
  function matrix(word) {
    const result = Array.from({length: 5}, () => Array(5).fill(0));
    pairs.forEach(([i, j], index) => result[i][j] = result[j][i] = Number(word[index]));
    return result;
  }
  const dictionary = new Map();
  for (let target = 0; target < targets.length; target++) {
    const old = matrix(targets[target].word);
    for (const permutation of orders) {
      const raw = pairs.map(([i, j]) => old[permutation[i]][permutation[j]]);
      const names = new Map();
      const normalized = raw.map(color => {
        if (!names.has(color)) names.set(color, names.size);
        return names.get(color);
      }).join('');
      if (dictionary.has(normalized)) continue;
      const colors = Array.from({length: 6}, (_, color) => names.has(color) ? names.get(color) : -1);
      const remaining = Array.from({length: 6}, (_, color) => color).filter(color => !colors.includes(color));
      for (let color = 0; color < 6; color++) if (colors[color] < 0) colors[color] = remaining.shift();
      dictionary.set(normalized, {target,
        sites: permutation.map((_, i) => permutation.indexOf(i)), colors});
    }
  }
  const words = [];
  function enumerate(prefix, maximum) {
    if (prefix.length === 10) {
      words.push(prefix.join(''));
      return;
    }
    for (let color = 0; color <= Math.min(5, maximum + 1); color++) {
      enumerate(prefix.concat(color), Math.max(maximum, color));
    }
  }
  enumerate([], -1);
  const completionCache = new Map();
  function completions(remaining, used) {
    if (remaining === 0) return 1;
    const key = remaining + ',' + used;
    if (!completionCache.has(key)) {
      completionCache.set(key, used * completions(remaining - 1, used) +
        (used < 6 ? completions(remaining - 1, used + 1) : 0));
    }
    return completionCache.get(key);
  }
  function rank(word) {
    let used = 0, result = 0;
    for (let i = 0; i < word.length; i++) {
      const color = Number(word[i]);
      result += color * completions(word.length - i - 1, used);
      used = Math.max(used, color + 1);
    }
    return result;
  }
  const witnesses = [];
  const counts = {normalizedWords: words.length, kept: 0, excludedFive: 0,
    monochromaticFour: 0, directedEdges: 0};
  for (let index = 0; index < words.length; index++) {
    const word = words[index], actual = matrix(word);
    if (rank(word) !== index) throw new Error('Restricted-growth rank mismatch');
    let witness = dictionary.get(word);
    if (!witness) {
      for (let omitted = 0; omitted < 5 && !witness; omitted++) {
        const sites = Array.from({length: 5}, (_, i) => i).filter(i => i !== omitted);
        const lengths = new Set();
        for (let i = 0; i < 4; i++) {
          for (let j = i + 1; j < 4; j++) lengths.add(actual[sites[i]][sites[j]]);
        }
        if (lengths.size === 1) {
          const color = [...lengths][0];
          witness = {target: 2047, sites: sites.concat(omitted),
            colors: [color, ...Array.from({length: 6}, (_, i) => i).filter(i => i !== color)]};
        }
      }
      if (!witness) throw new Error('Uncovered five-site word ' + word);
    }
    if (new Set(witness.sites).size !== 5 || new Set(witness.colors).size !== 6) {
      throw new Error('Noninjective witness');
    }
    if (witness.target === 2047) {
      counts.monochromaticFour++;
      for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) if (i !== j) {
        if (actual[witness.sites[i]][witness.sites[j]] !== witness.colors[0]) {
          throw new Error('Invalid monochromatic witness');
        }
        counts.directedEdges++;
      }
    } else {
      const target = matrix(targets[witness.target].word);
      if (witness.target < catalogue.patterns.length) counts.kept++;
      else counts.excludedFive++;
      for (let i = 0; i < 5; i++) for (let j = 0; j < 5; j++) if (i !== j) {
        if (actual[witness.sites[i]][witness.sites[j]] !== witness.colors[target[i][j]]) {
          throw new Error('Invalid catalogue witness');
        }
        counts.directedEdges++;
      }
    }
    let packed = BigInt(witness.target);
    witness.sites.forEach((site, i) => packed |= BigInt(site) << BigInt(11 + 3 * i));
    witness.colors.forEach((color, i) => packed |= BigInt(color) << BigInt(26 + 3 * i));
    if (packed >= 1n << 44n) throw new Error('Witness exceeds 44 bits');
    witnesses.push(packed);
  }
  const blocks = [];
  for (let start = 0; start < witnesses.length; start += 256) {
    let packed = 0n;
    witnesses.slice(start, start + 256).forEach((witness, i) => packed |= witness << BigInt(44 * i));
    blocks.push('0x' + packed.toString(16));
  }
  for (let index = 0; index < witnesses.length; index++) {
    const decoded = (BigInt(blocks[Math.floor(index / 256)]) >> BigInt(44 * (index % 256))) &
      ((1n << 44n) - 1n);
    if (decoded !== witnesses[index]) throw new Error('Packed witness mismatch');
  }
  return {targets, blocks, counts, packing: {recordsPerBlock: 256, recordBits: 44,
    targetBits: 11, siteStart: 11, colorStart: 26, coordinateBits: 3, monochromaticTag: 2047}};
}

module.exports = { build };
