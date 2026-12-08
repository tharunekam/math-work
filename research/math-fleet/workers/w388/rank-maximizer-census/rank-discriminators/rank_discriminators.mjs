import { readFileSync } from "node:fs"
import { fileURLToPath } from "node:url"

const LEFT = 0
const CENTRE = 1
const RIGHT = 2

const questions = [
  { name: "left endpoint, rank", roles: [LEFT], label: "rank", minimum: 611 },
  { name: "centre, rank", roles: [CENTRE], label: "rank", minimum: 119 },
  { name: "right endpoint, rank", roles: [RIGHT], label: "rank", minimum: 611 },
  { name: "either endpoint, rank", roles: [LEFT, RIGHT], label: "rank", minimum: 1081 },
  { name: "either endpoint, rank and side", roles: [LEFT, RIGHT], label: "both", minimum: 1081 },
  { name: "any mark, role", roles: [LEFT, CENTRE, RIGHT], label: "role", minimum: 429 },
  { name: "any mark, rank", roles: [LEFT, CENTRE, RIGHT], label: "rank", minimum: 3055 },
  { name: "any mark, rank and role", roles: [LEFT, CENTRE, RIGHT], label: "both", minimum: 3055 },
]

function label(rank, role, question) {
  if (question.label === "role") return 1 + role
  if (question.label === "rank") return rank
  return 3 * rank + role
}

// The fixed primes are pairwise distinct. A projected start modulo m
// satisfies exactly the conditions at fixed primes dividing m.
function project(fixed, modulus) {
  let start = 0
  let period = 1
  for (const [prime, value] of fixed) {
    if (modulus % prime !== 0) continue
    while (start % prime !== value) start += period
    period *= prime
  }
  return { start, period }
}

function decode(data, question, modulus) {
  const labels = new Int16Array(modulus)
  for (const [rankString, group] of Object.entries(data)) {
    const rank = Number(rankString)
    for (const cylinder of group.cylinders) {
      const { start, period } = project(cylinder.fixed, modulus)
      for (const role of question.roles) {
        const mark = (start + role * group.gap / 2) % period
        const value = label(rank, role, question)
        for (let residue = mark; residue < modulus; residue += period) {
          if (labels[residue] !== 0 && labels[residue] !== value) return null
          labels[residue] = value
        }
      }
    }
  }
  return labels
}

// Intersections give an independent minimum-product computation for distinct
// rank labels. A shared prime separates two translated systems exactly when
// their two fixed residues at that prime disagree.
function separateDistinctRanks(data, roles) {
  const ranks = Object.keys(data).map(Number)
  const families = new Map()
  let comparisons = 0
  for (let i = 0; i < ranks.length; i++) {
    const groupA = data[ranks[i]]
    for (let j = i + 1; j < ranks.length; j++) {
      const groupB = data[ranks[j]]
      for (const a of groupA.cylinders) {
        for (const b of groupB.cylinders) {
          const fixedB = new Map(b.fixed)
          for (const u of roles) {
            for (const v of roles) {
              comparisons++
              const delta = u * groupA.gap / 2 - v * groupB.gap / 2
              const conflicts = a.fixed.filter(([p, r]) =>
                fixedB.has(p) && (r + delta - fixedB.get(p)) % p !== 0
              ).map(([p]) => p)
              if (!conflicts.length) throw Error("Compatible marks at distinct ranks")
              families.set(conflicts.join(","), conflicts)
            }
          }
        }
      }
    }
  }
  const minimal = []
  for (const primes of [...families.values()].sort((a, b) => a.length - b.length)) {
    if (!minimal.some(previous => previous.every(p => primes.includes(p)))) minimal.push(primes)
  }
  let best = Infinity
  function search(remaining, product) {
    if (remaining.length === 0) {
      best = Math.min(product, best)
      return
    }
    for (const prime of remaining[0]) {
      if (product * prime >= best) continue
      search(remaining.filter(set => !set.includes(prime)), product * prime)
    }
  }
  search(minimal, 1)
  return { comparisons, minimal: minimal.length, least: best }
}

function check(data) {
  const results = []
  for (const question of questions) {
    for (let modulus = 1; modulus < question.minimum; modulus++) {
      if (decode(data, question, modulus) !== null) {
        throw Error(question.name + " also separates at modulus " + modulus)
      }
    }
    const labels = decode(data, question, question.minimum)
    if (labels === null) throw Error(question.name + " did not separate")
    const used = Array.from(labels).filter(value => value !== 0).length
    results.push({ question: question.name, minimum: question.minimum, used })
  }
  const finalQuestion = questions[questions.length - 1]
  const labels = decode(data, finalQuestion, finalQuestion.minimum)
  const classes = []
  for (let residue = 0; residue < labels.length; residue++) {
    const value = labels[residue]
    if (value === 0) continue
    classes.push([residue, Math.floor(value / 3), ["left", "centre", "right"][value % 3]])
  }
  if (classes.length !== 108 || new Set(classes.map(x => x.slice(1).join("/"))).size !== 42) {
    throw Error("Unexpected class census")
  }
  const independent = { left: separateDistinctRanks(data, [LEFT]), mixed: separateDistinctRanks(data, [LEFT, CENTRE, RIGHT]) }
  if (independent.left.least !== 611 || independent.mixed.least !== 3055) throw Error("Independent minima disagree")
  return { results, classes, independent }
}

const directory = fileURLToPath(new URL(".", import.meta.url))
const data = JSON.parse(readFileSync(process.argv[2] ?? directory + "physical-starts.json", "utf8"))
const verified = check(data)
const expected = JSON.parse(readFileSync(directory + "rank-discriminators.json", "utf8"))
if (JSON.stringify(expected) !== JSON.stringify(verified)) {
  throw Error("Published discriminator tables differ")
}
for (const row of verified.results) {
  console.log(row.question + ": least modulus " + row.minimum + ", " + row.used + " residues")
}
