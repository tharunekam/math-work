// Run node controlled_upper.mjs, optionally adding an integer maximum window size.
import { createHash } from "node:crypto";

const cases = [
  { columns: 2, width: 8, coefficient: 5, rate: 3 },
  { columns: 4, width: 10, coefficient: 12, rate: 19 },
  { columns: 4, width: 16, coefficient: 19, rate: 30 },
  { columns: 4, width: 20, coefficient: 26, rate: 41 },
  { columns: 4, width: 21, coefficient: 40, rate: 63 },
  { columns: 4, width: 22, coefficient: 47, rate: 74 },
];

function whiteCount(state, columns) {
  let whites = 0;
  for (let j = 0; j < columns; j++) whites += 1 - ((state >>> j) & 1);
  return whites;
}

function solve({columns, width, coefficient, rate}) {
  const n = 2 ** width, high = n / 2, mask = n - 1;
  const base = new Uint32Array(n), cost = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    base[s] = ((s << 1) ^ (s | (s >>> 1))) & mask;
    cost[s] = coefficient * whiteCount(s, columns) - rate;
  }
  let potential = new Int32Array(n), next = new Int32Array(n);
  let iterations = 0;
  while (true) {
    let changed = false;
    for (let s = 0; s < n; s++) {
      const outside0 = base[s], outside1 = outside0 ^ ((s & high) ? 0 : high);
      const best0 = Math.min(potential[outside0], potential[outside0 ^ 1]);
      const best1 = Math.min(potential[outside1], potential[outside1 ^ 1]);
      next[s] = Math.max(potential[s], cost[s] + Math.max(best0, best1));
      if (next[s] !== potential[s]) changed = true;
    }
    if (!changed) break;
    [potential, next] = [next, potential];
    if (++iterations > 1000) throw Error("fixed point did not stabilize");
  }
  let maximum = 0, successful = 0;
  for (let s = 0; s < n; s++) {
    maximum = Math.max(maximum, potential[s]);
    // Independent cellwise update. Each true exterior bit must admit a left control.
    for (let right = 0; right < 2; right++) {
      let found = false;
      for (let left = 0; left < 2; left++) {
        const data = (s << 1) | left | (right << (width + 1));
        let successor = 0;
        for (let j = 0; j < width; j++) {
          const a = (data >>> j) & 1, b = (data >>> (j+1)) & 1, c = (data >>> (j+2)) & 1;
          successor |= (a ^ (b | c)) << j;
        }
        if (potential[successor] + coefficient * whiteCount(s, columns) <= potential[s] + rate) {
          found = true;
          break;
        }
      }
      if (!found) throw Error("uncovered transition at " + s + "," + right);
      successful++;
    }
  }
  if (maximum >= 65536) throw Error("potential exceeds unsigned 16-bit storage");
  const bytes = Buffer.alloc(n*2);
  for (let s = 0; s < n; s++) bytes.writeUInt16LE(potential[s], 2*s);
  const digest = createHash("sha256").update(bytes).digest("hex");
  return {columns, width, coefficient, rate, states: n, independentTransitions: successful,
          iterations, maximum, encoding:"uint16-le", tableSha256: digest};
}

for (const task of cases.filter(t => t.width <= Number(process.argv[2] || 22))) {
  console.log(JSON.stringify(solve(task)));
}
