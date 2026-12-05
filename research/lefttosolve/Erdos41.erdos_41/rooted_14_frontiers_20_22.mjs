// Run with Node.js: node rooted_14_frontiers_20_22.mjs
// An optional JSON file supplies further cases. Rank is one-based.
import { readFileSync } from 'node:fs';
const root = [0, 1, 4, 26, 38, 83, 126, 300, 393, 546, 769, 1007, 1297, 1566];
const defaultCases = [
  { rank: 20, numerator: 7330, denominator: 6859, special: [],
    tail: [2704, 4347, 4979, 6088, 7330, 8483] },
  { rank: 21, numerator: 10704, denominator: 9261,
    special: [6055, 6080, 10357, 3781, 3944, 4178],
    tail: [3141, 4501, 5133, 6589, 7921, 8993, 10704] },
  { rank: 22, numerator: 12861, denominator: 10648, special: [4127, 5450],
    tail: [2704, 3946, 4578, 6460, 8193, 9358, 11084, 12861] },
];

function addEntry([one, two, three], value) {
  const x = BigInt(value);
  return [
    one | (1n << x),
    two | (one << x) | (1n << (2n*x)),
    three | (two << x) | (one << (2n*x)) | (1n << (3n*x)),
  ];
}

// Directly verify each published positive witness independently of bit shifts.
function checkTriples(row) {
  const sums = new Set();
  for (let i = 0; i < row.length; i++) {
    for (let j = i; j < row.length; j++) {
      for (let k = j; k < row.length; k++) {
        const sum = row[i] + row[j] + row[k];
        if (sums.has(sum)) throw Error(`Repeated sum ${sum}`);
        sums.add(sum);
      }
    }
  }
  return sums.size;
}

function search(deadlines, special = null, gapMask = 0n) {
  const levels = deadlines.map(() => 0);
  const terminal = [];
  function visit(row, state, depth) {
    const low = row.at(-1) + 1;
    const width = deadlines[depth] - low + 1;
    if (width <= 0) return;

    let twiceMask = 0n;
    for (const a of row) twiceMask |= state[2] >> BigInt(a);
    let blocked = 0n;
    for (const a of row) blocked |= twiceMask >> BigInt(a);
    if (gapMask) for (const a of row) blocked |= gapMask << BigInt(a);
    let gaps = (~blocked >> BigInt(low)) & ((1n << BigInt(width)) - 1n);

    for (let offset = 0; gaps; gaps >>= 32n, offset += 32) {
      let word = Number(gaps & 0xffffffffn);
      while (word) {
        const bit = word & -word;
        word &= word - 1;
        const x = low + offset + 31 - Math.clz32(bit);
        if ((special === null || special.has(x)) && ((twiceMask >> BigInt(2*x)) & 1n)) continue;
        levels[depth]++;
        row.push(x);
        if (depth + 1 === deadlines.length) terminal.push(row.slice(root.length));
        else visit(row, addEntry(state, x), depth + 1);
        row.pop();
      }
    }
  }
  visit([...root], root.reduce(addEntry, [0n, 0n, 0n]), 0);
  return { levels, terminal };
}

const seedGapMode = process.argv.slice(2).includes('--seed-gaps');
const input = process.argv.slice(2).find(arg => arg !== '--seed-gaps');
const cases = input ? JSON.parse(readFileSync(input, 'utf8')) : defaultCases;
const extraGapChecks = new Map([[21, [10357]], [24, [8636]]]);
const halfDifferences = new Set(root.flatMap(a => root.filter(b => b < a && (a-b)%2 === 0).map(b => (a-b)/2)));
const seedMask = [...halfDifferences].reduce((mask, d) => mask | (1n << BigInt(d)), 0n);
for (const item of cases) {
  const { rank, numerator, denominator, tail, special } = item;
  const deadline = (i, strict) => Math.floor((numerator * i**3 - Number(strict)) / denominator);
  const ranks = Array.from({length: rank-root.length}, (_, i) => root.length+i+1);
  const strict = ranks.map(i => deadline(i, true));
  const inclusive = ranks.map(i => deadline(i, false));
  if (seedGapMode) {
    const extra = item.gapSpecial ?? extraGapChecks.get(rank) ?? [];
    const checked = search(strict, new Set(extra), seedMask);
    if (checked.terminal.length) throw Error('A strict leaf survived the seed-gaps check');
    console.log(JSON.stringify({rank, halfDifferences: halfDifferences.size, extra, levels: checked.levels}));
    continue;
  }
  const exactStrict = search(strict);
  const exactInclusive = search(inclusive);
  const relaxedStrict = special === null ? null : search(strict, new Set());
  const sparseStrict = special?.length ? search(strict, new Set(special)) : relaxedStrict;
  if (exactStrict.terminal.length || sparseStrict?.terminal.length) throw Error("Unexpected strict leaf");
  if (JSON.stringify(exactInclusive.terminal) !== JSON.stringify([tail])) throw Error("Unexpected equality leaves");
  const row = [...root, ...tail];
  if (row.some((x, j) => x > deadline(j+1, false))) throw Error("Missed deadline");
  const triples = checkTriples(row);
  console.log(JSON.stringify({rank, numerator, denominator, strict, inclusive, triples,
    exactStrictLevels: exactStrict.levels, inclusiveLevels: exactInclusive.levels,
    oneCopyStrictLevels: relaxedStrict?.levels, sparseStrictLevels: sparseStrict?.levels,
    sparseKeys: special, uniqueTail: tail}));
}
