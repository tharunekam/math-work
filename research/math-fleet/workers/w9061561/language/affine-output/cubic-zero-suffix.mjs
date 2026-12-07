// node cubic-zero-suffix.mjs
import { lift } from "./cubic-zero-terminal.mjs";

const limit = 100000;
const terminalIndices = [];
for (let s = 0; s < limit; s++)
  if (5 * s * (s + 1) % limit === 0) terminalIndices.push(s);

// For odd r, (9-r^2)/8 is integral and is periodic modulo m after 4m
// steps since ((r+4m)^2-r^2)/8 = mr+2m^2.
const terminalRoots = new Set();
for (let r = 1; r < 4 * limit; r += 2) {
  const q = (9 - r * r) / 8;
  const unitsDigit = (q % 10 + 10) % 10;
  if ((q - unitsDigit) % limit === 0) terminalRoots.add(r % limit);
}

function projections(values, modulus) {
  return [...new Set(Array.from(values, value => value % modulus))].sort((a, b) => a - b);
}

const oddFactors = terminalIndices.map(s => 2 * s + 1);
const initial = [-1, 1].map(sign => ({sign, U: 0, z: 0, B: 0, C: 0}));
const counts = [];
let last = new Map();
for (let width = 1; width <= 5; width++) {
  const modulus = 10 ** width;
  const previous = modulus / 10;
  const directCache = new Map();
  const reverseCache = new Map();
  const next = new Map();
  let count = 0;
  for (const y of projections(oddFactors, modulus)) {
    for (const r of projections(terminalRoots, modulus)) {
      for (let terminal = 0; terminal < 10; terminal++) {
        const parent = width === 1 ? initial : last.get([y % previous, r % previous, terminal].join(","));
        if (!parent) continue;
        const direct = lift(parent, modulus, r, false, terminal, y, directCache);
        const reverse = lift(parent, modulus, r, true, terminal, y, reverseCache);
        if (direct.length !== reverse.length || !direct.every((row, i) =>
          row.sign === reverse[i].sign && row.U === reverse[i].U && row.z === reverse[i].z &&
          row.B === reverse[i].B && row.C === reverse[i].C)) throw new Error("word orientation mismatch");
        if (direct.length) {
          next.set([y, r, terminal].join(","), direct);
          count += direct.length;
        }
      }
    }
  }
  counts.push({width, tuples:count, terminalProfiles:next.size});
  last = next;
}
if (last.size) throw new Error("a local tuple survived");
console.log(JSON.stringify({terminalIndices, terminalRoots:projections(terminalRoots, limit), counts}, null, 2));
