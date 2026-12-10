// Reproduce from repository root: node verification/pointwise-representability/session-87e9/integration/sample.mjs
// Independent finite examples for the numeric restoration interface, not a proof.
// Sieve: sess-20261208-1450-91c7b2. Certificate: a639. Test: sess-20261210-010820-87e9.
function check(source) {
  function ensure(p, msg) { if (!p) throw new Error(msg) }
  function table(name) {
    const body = source.match(new RegExp("def " + name + " : List [A-Za-z]+ := \\[([^\\]]*)\\]"))[1]
    return Array.from(body.matchAll(/\(([^()]+)\)/g), m => m[1].split(",").map(Number))
  }
  function scalar(name) {
    return BigInt(source.match(new RegExp("def " + name + " : Nat := (\\d+)"))[1])
  }
  function gcd(a, b) {
    while (b) [a, b] = [b, a % b]
    return a
  }
  const rows = table("rows"), steps = table("steps"), core = table("coreRows")
  const period = scalar("period"), bound = scalar("survivorLowerBound")
  ensure(rows.length === 575 && steps.length === 231 && core.length === 48, "shape")
  let N = period, left = rows, product = 735n, trace = [], charged = 0
  for (const [q, e, k] of steps) {
    const Q = BigInt(q)
    ensure(q > k && e > 0 && N % Q === 0n, "budget or period")
    const small = N / Q, yes = [], no = []
    for (const row of left) {
      const M = BigInt(row[1])
      ensure(M > 1n && N % M === 0n, "modulus")
      if (M % (Q ** BigInt(e)) === 0n) {
        const d = M / Q
        ensure(d > 0n && small % d === 0n && gcd(Q, small / d) === 1n, "charged")
        yes.push(row)
      } else {
        ensure(small % M === 0n, "retained")
        no.push(row)
      }
    }
    ensure(yes.length === k, "multiplicity")
    charged += k
    trace.push({q, k, N, small, yes})
    left = no
    N = small
    product *= BigInt(q - k)
  }
  ensure(charged === 527 && N === 2027025n && product === bound, "endpoints")
  ensure(JSON.stringify(left) === JSON.stringify(core), "terminal core")
  function scenario(id, f) {
    const residues = new Map(rows.map(([p,m]) => [p, f(p) % m]))
    ensure(residues.size === rows.length, "distinct row keys")
    let seeds = []
    for (let b=0; b < Number(N) && seeds.length < 735; ++b)
      if (core.every(([p,m]) => b % m !== residues.get(p))) seeds.push(b)
    ensure(seeds.length === 735, "initial safety")
    const values = new Set(), samples = []
    let trials = 0, rejected = 0, finalTests = 0, recovered = 0, exhaustive = 0
    for (let j=0; j<seeds.length; ++j) {
      let x = BigInt(seeds[j]), digits = []
      for (let i=trace.length-1; i>=0; --i) {
        const {q, k, N: large, small, yes} = trace[i]
        ensure(0n <= x && x < small, "reached bound")
        // Examine every digit of one reached fiber at each stage independently.
        if (j === 0) {
          const blocked = new Set()
          for (const [p,m] of yes) {
            const b = Number(x % BigInt(m)), step = Number(small % BigInt(m))
            let hits = 0
            for (let t=0; t<q; ++t) {
              ++exhaustive
              if ((b + t * step) % m === residues.get(p)) { ++hits; blocked.add(t) }
            }
            ensure(hits <= 1, "nonunique forbidden digit")
          }
          ensure(q - blocked.size >= q - k, "fiber count")
        }
        // Start at varying digits, including q-1, to avoid always taking leading zero.
        let chosen = -1
        for (let t=0; t<q; ++t) {
          const digit = (q - 1 + j * 37 + i * 17 + t) % q
          const y = x + BigInt(digit) * small
          ++trials
          if (yes.every(([p,m]) => Number(y % BigInt(m)) !== residues.get(p))) {
            chosen = digit
            ensure(y < large, "new bound")
            digits.unshift(digit)
            x = y
            break
          }
          ++rejected
        }
        ensure(chosen >= 0, "empty fiber")
      }
      ensure(x < period && !values.has(x), "numeric collision or overflow")
      values.add(x)
      for (const [p,m] of rows) {
        ++finalTests
        ensure(Number(x % BigInt(m)) !== f(p) % m, "final forbidden class")
      }
      // Recover every digit using the original forward order and then the seed.
      let back = x
      for (let i=0; i<steps.length; ++i) {
        ensure(back / trace[i].small === BigInt(digits[i]), "reverse digit order")
        back %= trace[i].small
        ++recovered
      }
      ensure(back === BigInt(seeds[j]), "core recovery")
      if (j === 0 || j === seeds.length-1)
        samples.push({seed:seeds[j], value:String(x), first_digits:digits.slice(0,4), last_digits:digits.slice(-4)})
    }
    return {id, distinct_seeds:seeds.length, distinct_outputs:values.size, trials,
      rejected, final_row_checks:finalTests, digits_recovered:recovered,
      exhaustive_charged_digit_checks:exhaustive, samples}
  }
  return {method:"Independent finite examples only; no proof or upstream acceptance.",
    certificate_blob:"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f",
    rows:rows.length, steps:steps.length, charged, core_rows:core.length,
    period:String(period), product_bound:String(bound),
    scenarios:[scenario("zero", () => 0),
      scenario("noncanonical", p => (p * 48271) % 65537 + 17 * p + 31)]}
}
import { readFileSync } from "node:fs"
import { createHash } from "node:crypto"
const bytes = readFileSync("lemmas/SunPeelingCertificateA639.lean")
const digest = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex")
if (digest !== "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f") throw new Error("certificate differs")
console.log(JSON.stringify(check(bytes.toString("utf8")), null, 2))
