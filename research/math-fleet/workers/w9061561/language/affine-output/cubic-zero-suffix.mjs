// node cubic-zero-suffix.mjs
import { lift, terminalSuffix } from "./cubic-zero-terminal.mjs";

const limit = 100000;
const divisor = Number(process.argv[2] ?? 2000);
if (![200, 2000, 20000].includes(divisor)) throw new RangeError("expected 200, 2000, or 20000");
const classes = [];
const rootsBySuffix = new Map();
for (let s = 0; s < limit; s++) {
  if (s * (s + 1) % divisor) continue;
  const suffix = 5 * s * (s + 1) % limit;
  classes.push({s, y:(2*s+1)%limit, suffix});
  if (!rootsBySuffix.has(suffix)) rootsBySuffix.set(suffix, new Set());
}

// The terminal signed residue (9-r²)/8 minus its input units digit is
// periodic in r modulo 4m; compute its actual unsigned word at each root.
for (let r = 1; r < 4 * limit; r += 2) {
  const roots = rootsBySuffix.get(terminalSuffix(r, limit));
  if (roots) roots.add(r % limit);
}
const pairs = [];
for (const {y, suffix} of classes)
  for (const r of rootsBySuffix.get(suffix)) pairs.push([y, r]);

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
  const projections = new Set(pairs.map(([y,r]) => [y % modulus, r % modulus].join(",")));
  for (const pair of projections) {
    const [y,r] = pair.split(",").map(Number);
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
  counts.push({width, projectedPairs:projections.size, tuples:count, terminalProfiles:next.size});
  last = next;
}
if (divisor !== 200 && last.size) throw new Error("a local tuple survived");
const receipt={divisor, terminalIndexResidues:classes.length, terminalPairLifts:pairs.length, counts};
if (divisor === 200) {
  const possibleY=new Set(Array.from(last.keys(), key => Number(key.split(",")[0])));
  const surviving=new Set(classes.filter(row => possibleY.has(row.y)).map(row => row.s));
  const excluded=classes.filter(row => !surviving.has(row.s)).map(row => row.s);
  const excludedResidues=new Set(excluded.map(s => s % 2000));
  for (const s of surviving) excludedResidues.delete(s % 2000);
  receipt.survivingIndices=Array.from(surviving);
  receipt.excludedCount=excluded.length;
  receipt.fullyExcludedResiduesModulo2000=Array.from(excludedResidues).sort((a,b) => a-b);
}
console.log(JSON.stringify(receipt, null, 2));
