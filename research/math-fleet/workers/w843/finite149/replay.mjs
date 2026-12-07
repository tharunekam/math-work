import {readFileSync, readdirSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {isDeepStrictEqual} from "node:util";
import {deeperPlan} from "../finite139/plan-seven.mjs";
import {checkPiece} from "./check-piece.mjs";

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
const witness = read("./witness149.json");
const primes = Array.from({length: 148}, (_, i) => i + 2).filter(p => {
  for (let d = 2; d * d <= p; d++) if (p % d === 0) return false;
  return true;
});
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}
const period = primes.reduce((a, p) => a * BigInt(p), 1n);
const shift = BigInt(witness.shift);
if (shift < 0n || shift >= period || !isDeepStrictEqual(primes, witness.primes) ||
    witness.cutoff !== 149 || witness.length !== 431 || witness.width !== 432 ||
    witness.period !== String(period) || witness.divisors.length !== 431) throw new Error("invalid lower input");
const first = (period - shift) % period;
if (!isDeepStrictEqual(witness.endpoints, [String(first), String(first + 432n)]) ||
    gcd(first, period) !== 1n || gcd(first + 432n, period) !== 1n) throw new Error("nonunit endpoint");
for (let i = 0; i < witness.divisors.length; i++) {
  const divisor = witness.divisors[i], n = first + BigInt(i + 1);
  if (!primes.includes(divisor) || n % BigInt(divisor) !== 0n) throw new Error("uncovered interior site");
}
if (!isDeepStrictEqual(witness.residues, primes.map(p => Number(shift % BigInt(p))))) {
  throw new Error("published residue mismatch");
}
const seven = deeperPlan(149, 432, primes, [2,3,5,7]);
const preferred = seven.representatives.flatMap(s => Array.from({length:11}, (_, r) => s + "-" + r));
const eleven = deeperPlan(149, 432, primes, [2,3,5,7,11], preferred);
if (!isDeepStrictEqual(seven, read("./plan-seven.json")) || !isDeepStrictEqual(eleven, read("./plan-eleven.json"))) {
  throw new Error("affine plans failed regeneration");
}
let checked = new Map();
function accept(bytes) {
  const data = JSON.parse(bytes);
  const result = checkPiece(data);
  const key = data.profile.slice(1).join("-");
  if (!eleven.representatives.includes(key)) throw new Error("tree is outside the canonical source classes");
  const hash = createHash("sha256").update(bytes).digest("hex");
  if (!checked.has(key)) checked.set(key, {...result.proof, sha256: hash});
}
for (const [label, sealed] of Object.entries(read("./sealed.json"))) {
  const bytes = readFileSync(new URL(sealed.file, import.meta.url));
  if (createHash("sha256").update(bytes).digest("hex") !== sealed.sha256 ||
      JSON.parse(bytes).profile.slice(1).join("-") !== label) throw new Error("sealed source mismatch");
  accept(bytes);
  for (const [key, value] of Object.entries(sealed.proof)) {
    if (checked.get(label)[key] !== value) throw new Error("sealed obstruction receipt mismatch");
  }
}
const baseline = read("./certificates/0-0-0-0.json");
const invalid = [
  tree => tree.tree.children.pop(),
  tree => tree.tree.children[0].sites.push([...tree.tree.children[0].sites[0]]),
  tree => { tree.tree.children[0].sites[0][0] = 2; },
  tree => { tree.tree.children[0].sites[0][1] = 0; },
  tree => { tree.tree.children[0].sites = [[1,1]]; },
  tree => { tree.profile[0] = 1; },
];
for (const mutate of invalid) {
  const copy = structuredClone(baseline);
  mutate(copy);
  let rejected = false;
  try { checkPiece(copy); } catch { rejected = true; }
  if (!rejected) throw new Error("invalid proof fixture passed");
}
if (process.argv[2]) {
  for (const filename of readdirSync(process.argv[2]).sort()) {
    if (/^\d+-\d+-\d+-\d+\.json\.gz$/.test(filename)) {
      const data = gunzipSync(readFileSync(join(process.argv[2], filename)));
      if (JSON.parse(data).profile.slice(1).join("-") + ".json.gz" !== filename) throw new Error("mislabeled profile");
      accept(data);
    }
  }
}
const result = {
  cutoff: 149, lower: 431, width: 432, prime_count: primes.length,
  seven_profiles: seven.profiles, seven_representatives: seven.representatives.length,
  eleven_profiles: eleven.profiles, eleven_representatives: eleven.representatives.length,
  eleven_inverse_residue_checks: eleven.identities, rejected_negative_fixtures: invalid.length,
  profiles: Object.fromEntries(checked),
  complete_integer_upper: checked.size === eleven.representatives.length,
  kernel_upper: false,
};
if (process.argv[3]) writeFileSync(process.argv[3], JSON.stringify(result, null, 2) + "\n");
console.log(JSON.stringify({certified_classes: checked.size, total_classes: eleven.representatives.length,
  complete_integer_upper: result.complete_integer_upper, kernel_upper: false}));
