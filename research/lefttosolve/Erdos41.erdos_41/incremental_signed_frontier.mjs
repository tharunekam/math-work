// Run with Node.js: node incremental_signed_frontier.mjs [20|21|22|23|24]
// Each bitset holds the support of a fixed number of positive and negative
// summands. Negative a is stored at C-a, so every bit index is nonnegative.
const root = [0, 1, 4, 26, 38, 83, 126, 300, 393, 546, 769, 1007, 1297, 1566];
const cases = [
  [20, 7330, 6859],
  [21, 10704, 9261],
  [22, 12861, 10648],
  [23, 15325, 12167],
  [24, 18107, 13824],
];

function insertValue(previous, value, ceiling) {
  const next = previous.slice();
  const positive = BigInt(value);
  const negative = BigInt(ceiling - value);
  for (let p = 0; p <= 3; p++) {
    for (let q = 1; q <= 2; q++) {
      const i = 3*p + q;
      next[i] |= next[i-1] << negative;
    }
  }
  for (let p = 1; p <= 3; p++) {
    for (let q = 0; q <= 2; q++) {
      const i = 3*p + q;
      next[i] |= next[i-3] << positive;
    }
  }
  return next;
}

function enumerate(rank, numerator, denominator, strict) {
  const cap = Array.from({length: rank+1}, (_, i) =>
    Math.floor((numerator * i**3 - Number(strict)) / denominator));
  const ceiling = cap[rank];
  if (root.at(-1) > ceiling) throw Error("The ceiling must bound the initial row");
  const start = Array(12).fill(0n);
  start[0] = 1n;
  const initial = root.reduce((table, x) => insertValue(table, x, ceiling), start);
  const levels = Array(rank-root.length+1).fill(0);
  const leaves = [];
  function visit(row, table) {
    const depth = row.length;
    levels[depth-root.length]++;
    if (depth === rank) {
      leaves.push(row.slice(root.length));
      return;
    }
    const low = row.at(-1)+1;
    const width = cap[depth+1]-low+1;
    if (width <= 0) return;
    // The (3,2) coefficient excludes x+2A=3A and the (3,1)
    // coefficient excludes 2x+A=3A.
    const two = table[10] >> BigInt(ceiling);
    let stream = (~(table[11] >> BigInt(2*ceiling+low))) & ((1n << BigInt(width))-1n);
    for (let offset = 0; stream; stream >>= 32n, offset += 32) {
      let word = Number(stream & 0xffffffffn);
      while (word) {
        const bit = word & -word;
        word &= word-1;
        const x = low+offset+31-Math.clz32(bit);
        if ((two >> BigInt(2*x)) & 1n) continue;
        row.push(x);
        visit(row, row.length === rank ? table : insertValue(table, x, ceiling));
        row.pop();
      }
    }
  }
  visit([...root], initial);
  return {levels, states: levels.reduce((a,b) => a+b, 0), leaves};
}

const requested = process.argv[2] === undefined ? null : Number(process.argv[2]);
const selected = cases.filter(([rank]) => requested === null || rank === requested);
if (!selected.length) throw Error("Expected an integer rank from 20 through 24");
for (const [rank, numerator, denominator] of selected) {
  for (const strict of [true, false]) {
    const result = enumerate(rank, numerator, denominator, strict);
    if (result.leaves.length !== (strict ? 0 : 1)) throw Error("Unexpected equality-leaf count");
    console.log(JSON.stringify({rank, numerator, denominator, strict, ...result}));
  }
}
