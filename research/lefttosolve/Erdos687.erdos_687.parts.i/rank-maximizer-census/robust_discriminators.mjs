import { readFileSync } from "node:fs"
import { fileURLToPath } from "node:url"

function conflicts(data) {
  const ranks = Object.keys(data).map(Number)
  const unique = new Map()
  let comparisons = 0
  for (let i = 0; i < ranks.length; i++) {
    const a = data[ranks[i]]
    for (let j = i; j < ranks.length; j++) {
      const b = data[ranks[j]]
      for (let h = 0; h < a.cylinders.length; h++) {
        const ca = a.cylinders[h]
        for (let l = 0; l < b.cylinders.length; l++) {
          const cb = new Map(b.cylinders[l].fixed)
          for (let u = 0; u < 3; u++) {
            for (let v = 0; v < 3; v++) {
              if (i === j && u >= v) continue
              comparisons++
              const shift = (u * a.gap - v * b.gap) / 2
              const primes = ca.fixed.filter(([p, r]) =>
                cb.has(p) && (r + shift - cb.get(p)) % p !== 0
              ).map(([p]) => p)
              if (!primes.length) throw Error("Two labels can coincide")
              const key = primes.join(",")
              if (!unique.has(key)) {
                unique.set(key, { primes, example: [ranks[i], ranks[j], h, l, u, v] })
              }
            }
          }
        }
      }
    }
  }
  const minimal = []
  for (const row of [...unique.values()].sort((x, y) => x.primes.length - y.primes.length)) {
    if (!minimal.some(m => m.primes.every(p => row.primes.includes(p)))) minimal.push(row)
  }
  return { comparisons, distinct: unique.size, minimal }
}

// Every optimum uses primes from the minimal requirements. Once the exact
// subset of the smallest requirement has been chosen, the remaining primes
// are enumerated in increasing order up to the supplied feasible product.
function leastProduct(rules, distance, upper) {
  let best = BigInt(upper)
  let bestPrimes = null
  let tested = 0
  const first = rules[0].primes
  const rest = [...new Set(rules.flatMap(row => row.primes))].filter(p =>
    !first.includes(p)
  ).sort((a, b) => a - b)

  for (let mask = 0; mask < 2 ** first.length; mask++) {
    const fixed = first.filter((_, i) => (mask & (1 << i)) !== 0)
    if (fixed.length < distance) continue
    const chosen = new Set(fixed)
    function enumerate(start, product) {
      if (product > best) return
      tested++
      const feasible = rules.every(row => {
        let have = 0
        for (const p of row.primes) {
          if (chosen.has(p) && ++have === distance) return true
        }
        return false
      })
      if (feasible) {
        best = product
        bestPrimes = [...chosen].sort((a, b) => a - b)
        return
      }
      for (let i = start; i < rest.length; i++) {
        const prime = rest[i]
        const next = product * BigInt(prime)
        if (next > best) break
        chosen.add(prime)
        enumerate(i + 1, next)
        chosen.delete(prime)
      }
    }
    enumerate(0, fixed.reduce((a, p) => a * BigInt(p), 1n))
  }
  if (bestPrimes === null) throw Error("Upper product is infeasible")
  return { distance, minimum: String(best), primes: bestPrimes, tested }
}

function recover(data) {
  const { comparisons, distinct, minimal } = conflicts(data)
  const expected = ["3055", "295771", "60971079", "32673286711", "67862416498747"]
  const solutions = expected.map((x, i) => leastProduct(minimal, i + 1, x))
  if (solutions.some((x, i) => x.minimum !== expected[i])) throw Error("A smaller modulus exists")
  if (minimal[0].primes.length !== 5) throw Error("Unexpected maximum distance")
  return { comparisons, distinct, minimal: minimal.length, limitingPair: minimal[0], solutions }
}

const directory = fileURLToPath(new URL(".", import.meta.url))
const data = JSON.parse(readFileSync(process.argv[2] ?? directory + "physical-starts.json", "utf8"))
const answer = recover(data)
if (JSON.stringify(answer) !== JSON.stringify(JSON.parse(readFileSync(directory + "robust-discriminators.json", "utf8")))) {
  throw Error("Robust decoder certificate mismatch")
}
for (const row of answer.solutions) {
  console.log(row.distance + " differing primes: minimum modulus " + row.minimum)
}
