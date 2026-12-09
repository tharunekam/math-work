import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

function read(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function verifyRank(rank, group, expected, digest) {
  const halfWidth = (group.gap - 2) / 2;
  const smallPrimes = [];
  for (let n = 2; n < halfWidth; n++) {
    if (smallPrimes.every(p => p * p > n || n % p !== 0)) smallPrimes.push(n);
  }
  const coefficients = new Map();
  const duplicated = [];
  let terms = 0;
  let signedProducts = 0;
  function expand(rows, holes, sign) {
    const chosen = new Map(rows), anonymous = [];
    function visitHole(i) {
      if (i === holes.length) {
        const normalized = anonymous.map(t => [0,t / 2]);
        for (const [p,r] of chosen) {
          if (p === 2) continue;
          normalized.push([p, ((p - r) * ((p + 1) / 2)) % p]);
        }
        normalized.sort((a,b) => a[0] - b[0] || a[1] - b[1]);
        const key = normalized.map(([p,r]) => `${p}:${r}`).join("/");
        coefficients.set(key, (coefficients.get(key) || 0) + sign);
        signedProducts++;
        return;
      }
      const t = holes[i];
      anonymous.push(t);
      visitHole(i + 1);
      anonymous.pop();
      for (const p of smallPrimes) {
        if (chosen.has(p)) continue;
        chosen.set(p, (p - (t % p)) % p);
        visitHole(i + 1);
        chosen.delete(p);
      }
    }
    visitHole(0);
  }
  function visitFamily(indices, rows, next) {
    for (let j = next; j < group.cylinders.length; j++) {
      const c = group.cylinders[j];
      if (c.fixed.some(([p,r]) => rows.has(p) && rows.get(p) !== r)) continue;
      const union = new Map([...rows, ...c.fixed]);
      const holes = c.holes.filter(t => [...union].every(([p,r]) => (r+t)%p !== 0));
      const members = [...indices,j];
      if (holes.length < rank-union.size) throw Error("shorter than extremal rank");
      if (holes.length === rank-union.size) {
        terms++;
        if (members.length > 1) duplicated.push({members, holes});
        expand(union, holes, members.length % 2 ? 1 : -1);
      }
      visitFamily(members, union, j+1);
    }
  }
  visitFamily([], new Map(), 0);
  for (const [key,c] of coefficients) {
    if (c === 0) coefficients.delete(key);
    else if (c !== 1) throw Error(`bad signed coefficient ${key}: ${c}`);
  }
  const phaseDigest = digest([...coefficients.keys()].sort().join("\n") + "\n");
  if (coefficients.size !== expected.normalized || phaseDigest !== expected.phaseDigest) {
    throw Error(`phase mismatch for rank ${rank}`);
  }
  return {terms, duplicated, signedProducts, states: coefficients.size, phaseDigest};
}

const physical = read("physical-starts.json");
const census = read("census.json");
const digest = s => createHash("sha256").update(s).digest("hex");
let totalTerms = 0, totalStates = 0;
for (const [rank, data] of Object.entries(physical)) {
  const result = verifyRank(Number(rank), data, census[rank], digest);
  console.log(JSON.stringify({rank, ...result}));
  totalTerms += result.terms;
  totalStates += result.states;
}
if (totalTerms !== 108 || totalStates !== 12186) throw Error("global census mismatch");
