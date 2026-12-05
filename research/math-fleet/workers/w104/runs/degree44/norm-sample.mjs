// Reconstruct the last 14 degree-44 certificates by sampling norm parameters.
// Usage: node norm-sample.mjs residual.tsv > final.csv
import { readFileSync } from "node:fs"

const m = 22
const q = 2 ** m
const order = q * q - 1
const baseOrder = q - 1
const torusOrder = q + 1
const log = new Uint32Array(q)
const exp = new Uint32Array(baseOrder)
let generatorPower = 1
for (let j = 0; j < baseOrder; j++) {
  if (j > 0 && generatorPower === 1) throw Error("short generator cycle")
  log[generatorPower] = j
  exp[j] = generatorPower
  generatorPower *= 2
  if (generatorPower >= q) generatorPower ^= q | 3
}
if (generatorPower !== 1) throw Error("generator cycle did not close")

function multiply(x, y) {
  if (x === 0 || y === 0) return 0
  const sum = log[x] + log[y]
  return exp[sum >= baseOrder ? sum - baseOrder : sum]
}

function divide(x, y) {
  if (y === 0) throw Error("zero denominator")
  if (x === 0) return 0
  const diff = log[x] - log[y]
  return exp[diff < 0 ? diff + baseOrder : diff]
}

function power(x, exponent) {
  return x ? exp[(log[x] * exponent) % baseOrder] : 0
}

function trace(x) {
  let t = 0
  for (let j = 0; j < m; j++) {
    t ^= x
    x = multiply(x, x)
  }
  return t
}

let eta = 1
while (eta < q && trace(eta) !== 1) eta *= 2
if (eta === q) throw Error("invalid quadratic extension")

// Gaussian elimination for w^2+w=y. The high bit records inconsistency.
// Two small additive tables avoid a field-sized table of square roots.
const pivot = []
const preimage = []
for (let j = 0; j < m; j++) {
  let x = 1 << j
  let y = multiply(x, x) ^ x
  while (y) {
    const k = 31 - Math.clz32(y)
    if (pivot[k] === undefined) {
      pivot[k] = y
      preimage[k] = x
      break
    }
    y ^= pivot[k]
    x ^= preimage[k]
  }
}

function linearSolve(y) {
  let x = 0
  while (y) {
    const k = 31 - Math.clz32(y)
    if (pivot[k] === undefined) {
      y ^= 1 << k
      x ^= q
    } else {
      y ^= pivot[k]
      x ^= preimage[k]
    }
  }
  return x
}

const bits = Math.ceil(m / 2)
const chunk = 1 << bits
const lowRoot = Array.from({length: chunk}, (_, j) => linearSolve(j))
const highRoot = Array.from({length: q / chunk}, (_, j) => linearSolve(j << bits))
const root = y => lowRoot[y & (chunk - 1)] ^ highRoot[y >> bits]

// A packed element a+b*w is below 2^44. Bitwise operations work on the
// components independently, keeping every JavaScript integer exact.
const pack = (a, b) => a + b * q

function towerMultiply(x, y) {
  const a = x % q, b = Math.floor(x / q)
  const c = y % q, d = Math.floor(y / q)
  const ac = multiply(a, c), bd = multiply(b, d)
  return pack(ac ^ multiply(eta, bd), multiply(a ^ b, c ^ d) ^ ac)
}

function towerPower(x, n) {
  let z = 1
  while (n) {
    if (n % 2) z = towerMultiply(z, x)
    x = towerMultiply(x, x)
    n = Math.floor(n / 2)
  }
  return z
}

function add(x, y) {
  return pack((x % q) ^ (y % q), Math.floor(x / q) ^ Math.floor(y / q))
}

function derivative(x, d) {
  return add(towerPower(x, d), towerPower(add(x, 1), d))
}

function search(s, r, d) {
  let rotated = d
  for (let j = 0; j < 2*m && rotated % torusOrder !== 1; j++) {
    rotated = (2 * rotated) % order
  }
  if (rotated % torusOrder !== 1) throw Error("not a norm-family representative")
  const i = (rotated - 1) / torusOrder
  const pairs = 1 << 17
  const head = new Int32Array(q)
  const next = new Int32Array(pairs)
  for (let j = 0; j < pairs; j++) {
    const z = 2*j
    const key = power(z, i) ^ power(z + 1, i)
    next[j] = head[key]
    head[key] = j + 1
  }

  let inputsTested = 0
  for (let attempt = 0; attempt < 25; attempt++) {
    const start = 2 + attempt*67
    const t = attempt === 0 && (i & (i-1)) !== 0
      ? 1 : multiply(start, power(start ^ 1, i))
    const hits = new Map()
    for (let b = 2; b < q; b++) {
      const key = divide(t, multiply(b, power(b ^ 1, i)))
      if (head[key] === 0) continue
      const b2 = multiply(b, b)
      const diff = divide(t, b)
      for (let entry = head[key]; entry; entry = next[entry-1]) {
        inputsTested++
        const z = 2*(entry-1)
        const norm = multiply(z, b ^ 1)
        const w = root(divide(norm, b2) ^ eta)
        if (w >= q) continue
        let a = multiply(b, w)
        let real = multiply(a, diff) ^ power(norm ^ b ^ 1, i)
        if ((real ^ t) < real) {
          real ^= t
          a ^= b
        }
        const x = pack(a & ~1, b)
        const witnesses = hits.get(real)
        if (witnesses === undefined) {
          hits.set(real, [x])
          continue
        }
        if (witnesses.includes(x)) continue
        witnesses.push(x)
        if (witnesses.length === 3) {
          witnesses.sort((u, v) => u-v)
          const output = derivative(witnesses[0], d)
          if (!witnesses.every(u => derivative(u, d) === output)) {
            throw Error("six-input replay failed")
          }
          return [s, r, d, 6, output, ...witnesses, inputsTested]
        }
      }
    }
  }
  throw Error("sample did not produce a certificate for " + [s,r].join(","))
}

console.log("s,r,d,status,output,x0,x1,x2,inputs_tested")
for (const line of readFileSync(process.argv[2], "utf8").trim().split(/\r?\n/)) {
  const [s,r,d,u,v] = line.trim().split(/\s+/).map(Number)
  if (s < u || (s === u && r <= v)) console.log(search(s, r, d).join(","))
}
