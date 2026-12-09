import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

const [sourceFile, fixtureFile] = process.argv.slice(2);
const source = readFileSync(sourceFile, "utf8");
const fixtureBytes = readFileSync(fixtureFile);
const fixtureBlob = createHash("sha1").update("blob " + fixtureBytes.length + "\0").update(fixtureBytes).digest("hex");
if (fixtureBlob !== "e162822112ab0fdbd33f63186889384d7b800bb1") throw Error("unrecognized conductor fixture");
const fixture = JSON.parse(fixtureBytes.toString("utf8"));
const natural = name => BigInt(source.match(new RegExp("def " + name + " : ℕ := (\\d+)"))[1]);
const stride = natural("stride");
const width = natural("width");
const bound = natural("bound");
const prefixMod = natural("prefixMod");
const cap = (1n << width) - 1n;
const headLine = source.match(/def headMasks : List \(ℕ × ℕ\) := \[([^\]]+)\]/)[1];
const head = Array.from(headLine.matchAll(/\((\d+),(\d+)\)/g), m => [BigInt(m[1]), BigInt(m[2])]);
const basis = {pat: [], clip: []};
const pattern = /def (pat|clip)\d+ : BasisPattern := ⟨(\d+),(0x[0-9a-f]+),(\d+),\n  ([^\n]+)⟩/g;
let bitsChecked = 0;
for (const m of source.matchAll(pattern)) {
  const q = BigInt(m[2]), mask = BigInt(m[3]), inverse = BigInt(m[4]);
  let tape;
  if (!m[5].includes(" ")) {
    tape = BigInt(m[5]);
  } else {
    const expr = m[5].match(/^\((0x[0-9a-f]+) \* \(\(2\^(\d+)-1\) \/ \(2\^(\d+)-1\)\)\) % 2\^(\d+)$/);
    if (!expr || BigInt(expr[3]) !== q || BigInt(expr[4]) !== width + q) throw Error("invalid geometric tape");
    tape = BigInt(expr[1]) * (((1n << BigInt(expr[2])) - 1n) / ((1n << q) - 1n)) % (1n << (width + q));
  }
  if ((stride * inverse) % q !== 1n) throw Error("invalid basis inverse");
  for (let i = 0n; i < width + q; i++) {
    if (((tape >> i) & 1n) !== ((mask >> ((stride * i) % q)) & 1n)) throw Error("bad periodic bit");
    bitsChecked++;
  }
  basis[m[1]].push({q, inverse, tape});
}
const parts = Array.from(source.matchAll(/private def fusedPart\d+ : List ℕ := \[([^\]]+)\]/g), m => m[1].split(",").map(BigInt)).flat();
const reps = new Map(Array.from(source.match(/private def representatives[^\n]+/)[0].matchAll(/\((\d+),⟨(\d+),(\d+),(\d+)⟩\)/g), m => [m[1], m.slice(2).map(BigInt)]));
const seen = new Set(), used = new Set(), groups = fixture.groups;
const counter = {rows: 0, ordinaryOperations: 0, clipOperations: 0, postOrdinary: 0, sentinel: 0, groupCovered: 0, literals: 0};
function popcount(bits) {
  let sum = 0;
  while (bits) {
    let part = Number(bits & 0xffffffffn) >>> 0;
    while (part) { part = (part & (part-1)) >>> 0; sum++; }
    bits >>= 32n;
  }
  return sum;
}
function visit(rest, mod, r) {
  if (rest < head.length) {
    const [q, mask] = head[rest];
    for (let t = 0n; t < q; t++) {
      const next = r + mod * t;
      if ((mask >> (next % q)) & 1n) visit(rest + 1, mod*q, next);
    }
    return;
  }
  if (mod !== stride || seen.has(String(r))) throw Error("duplicate or wrong-period CRT row");
  seen.add(String(r));
  counter.rows++;
  let bits = (1n << ((bound-r)/stride+1n))-1n;
  for (const [tag, steps] of [["pat", "ordinaryOperations"], ["clip", "clipOperations"]]) {
    for (const b of basis[tag]) {
      if (!bits) break;
      counter[steps]++;
      bits &= (b.tape >> ((b.inverse*r)%b.q)) & cap;
    }
    if (tag === "pat") counter.postOrdinary += popcount(bits);
  }
  for (let offset = 0; bits; offset += 32, bits >>= 32n) {
    let limb = Number(bits & 0xffffffffn) >>> 0;
    while (limb) {
      const bit = 31 - Math.clz32(limb & -limb);
      limb = (limb & (limb-1)) >>> 0;
      const n = r + stride * BigInt(offset+bit), k = (n-1n)/278460n;
      if (n > bound || 278460n*k+1n !== n) throw Error("bad endpoint or base congruence");
      if (n === 1n) { counter.sentinel++; continue; }
      if (groups.some(g => g.rows.some(row => k % BigInt(g.m) === BigInt(row[0])))) { counter.groupCovered++; continue; }
      const [a,b,t] = reps.get(String(k)) || [];
      if (!a || !b || !t) throw Error("missing literal witness");
      const q = 5n*a*b*t - 1n, v = (a*n+b)/q, x = b*t*(a*n+b)/q;
      if (q*v !== a*n+b || 5n*x<=n || 3n*x>n || 108n*(5n*x-n)>n || x%b || x%v || (b+v)%(5n*x-n)) throw Error("invalid literal weighted-divisor witness");
      counter.literals++; used.add(String(k));
    }
  }
}
for (const r of parts) visit(3, prefixMod, r);
if (counter.sentinel !== 1 || counter.postOrdinary !== 15827 || counter.groupCovered !== 125 || counter.literals !== 66 || used.size !== reps.size) throw Error("incomplete literal coverage");
console.log(JSON.stringify({inputSHA256: createHash("sha256").update(source).digest("hex"), width: Number(width), stride: String(stride), bitsChecked, ...counter}, null, 2));
