/* Replay the numerical obligations in the committed Lean declarations.
   Run from the repository root: node <this-file>.mjs
   The Lean build independently checks the component-divisibility arguments. */
import {readFileSync} from "node:fs";
import {strict as assert} from "node:assert";

function verify(source) {
  function requireThat(condition, description) {
    if (!condition) throw new Error(description);
  }
  function primeByTrial(n) {
    if (n < 2n) return false;
    for (let d = 2n; d*d <= n; d++) if (n % d === 0n) return false;
    return true;
  }
  function powerMod(a, e, n) {
    let v = 1n;
    while (e) {
      if (e % 2n) v = v*a % n;
      a = a*a % n;
      e /= 2n;
    }
    return v;
  }
  const primes = new Set();
  let orderChecks = 0;
  const decl = /private theorem lucas_(\d+) : Nat.Prime (\d+) :=\s+Repeated53Levels\.prime_of_lucas (\d+) (\d+) (\d+) \[([^\]]*)\]/g;
  for (const [,name,literal,numeral,witness,fuel,factors] of source.matchAll(decl)) {
    const p = BigInt(numeral), a = BigInt(witness);
    requireThat(name === numeral && literal === numeral && p > 1n && p < 16n ** BigInt(fuel), "Lucas parameters "+p);
    let product = 1n;
    for (const [,qText,eText] of factors.matchAll(/\((\d+), (\d+)\)/g)) {
      const q = BigInt(qText), e = BigInt(eText);
      requireThat(e > 0n && (primes.has(q) || (q < 1000n && primeByTrial(q))), "uncertified predecessor "+q);
      requireThat(powerMod(a,(p-1n)/q,p) !== 1n, "Lucas order "+p+" / "+q);
      product *= q ** e;
      ++orderChecks;
    }
    requireThat(product === p-1n && powerMod(a,p-1n,p) === 1n, "Lucas certificate "+p);
    primes.add(p);
  }
  const target = source.split("private theorem impossible")[1].split("\n/--")[0];
  const cases = target.split(/^  · /m).slice(1);
  const listed = source.match(/def forbidden : List ℕ :=\s*\[([^\]]+)\]/)[1].split(",").map(Number);
  const candidates = [];
  for (let i = 1; i <= 4096; i += 8) if (primeByTrial(BigInt(i))) candidates.push(i);
  const missing = candidates.filter(p=>!listed.includes(p));
  requireThat(JSON.stringify(missing) === "[2657,3761]", "exceptional primes");
  requireThat(JSON.stringify(listed) === JSON.stringify(candidates.filter(p=>!missing.includes(p))), "sorted complete list");
  requireThat(cases.length === listed.length, "case partition");
  let edges = 0;
  for (const [i,body] of cases.entries()) {
    let hasSeed = false;
    for (const [,divisor,square,seed,ordinary] of body.matchAll(/: (\d+)(\^2)? ∣ (?:2\^\(2\*(\d+)\)\+1|(\d+)\+1)/g)) {
      const d = BigInt(divisor)**(square ? 2n : 1n);
      if (seed) {
        hasSeed = true;
        requireThat(Number(seed) === listed[i], "branch seed "+listed[i]);
        requireThat((powerMod(2n,2n*BigInt(seed),d)+1n)%d === 0n,"binary edge "+seed+" / "+d);
      } else {
        requireThat((BigInt(ordinary)+1n)%d === 0n,"ordinary edge "+ordinary+" / "+d);
      }
      ++edges;
    }
    requireThat(hasSeed, "missing binary seed "+listed[i]);
  }
  const expectedEdges = source.includes("theorem excludes_unconditional ") ? 412 :
    source.includes("theorem excludes_four ") ? 398 : 394;
  requireThat(primes.size === 285 && orderChecks === 906 && edges === expectedEdges && cases.length === 131 && candidates.length === 133, "coverage totals");
  return {recursiveLucasCertificates:primes.size, LucasOrderChecks:orderChecks, literalDivisibilityChecks:edges,
    ordinaryPaths:cases.length, primesOneModuloEightThrough4096:candidates.length, remainingBeforeTripleTheorem:missing};
}
const result = verify(readFileSync(process.argv[2] ?? "lemmas/BinaryLeastPrimeCertificates.lean","utf8"));
assert.equal(result.ordinaryPaths+result.remainingBeforeTripleTheorem.length,result.primesOneModuloEightThrough4096);
console.log(JSON.stringify(result,null,2));
