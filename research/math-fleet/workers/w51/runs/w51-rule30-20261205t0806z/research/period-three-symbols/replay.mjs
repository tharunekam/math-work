import assert from 'node:assert/strict'

const F = x => (x >> 1n) ^ (x | (2n * x))
const triple = x => F(F(F(x)))
const width = x => x === 0n ? 0 : x.toString(2).length
const digit = x => Number(x & 7n)
const at = (s, i) => Number((s >> BigInt(i)) & 1n)
function firstBit(x, y) {
  const delta = x ^ y
  assert.notEqual(delta, 0n)
  return width(delta & -delta) - 1
}
function firstDigit(x, y) {
  let j = 0
  while (digit(x) === digit(y)) {
    x = triple(x)
    y = triple(y)
    j++
  }
  return j
}

let seed = 0xa2a872d939510a71n
const mask = (1n << 192n) - 1n
function random() {
  seed ^= (seed << 13n) & mask
  seed ^= seed >> 7n
  seed ^= (seed << 17n) & mask
  return seed &= mask
}

let pairComparisons = 0
let deepestPair = 0
for (let i = 0; i < 48000; i++) {
  const x = random()
  const a = BigInt(i % 192)
  const y = x ^ ((2n * random() + 1n) << a)
  const expected = Math.floor(firstBit(x, y) / 3)
  const actual = firstDigit(x, y)
  assert.equal(actual, expected)
  deepestPair = Math.max(deepestPair, actual)
  pairComparisons++
}

const shifts = {comparisons: 0, max_first_difference: 0, tight_examples: []}
for (let i = 1; i <= 8192; i++) {
  const n = i <= 4096 ? BigInt(i) : random() | (1n << 191n)
  const log = width(n) - 1
  const rows = [n]
  for (let j = 1; j <= 18; j++) rows.push(triple(rows.at(-1)))
  for (let t = 0; t < 8; t++) {
    for (let p = 1; p <= 10; p++) {
      const x = rows[t]
      const y = rows[t+p]
      const laterWidth = width(y)
      assert.equal(laterWidth, log + 1 + 3*(t+p))
      assert.equal(at(y, laterWidth-2), 1)
      assert.equal(at(x, laterWidth-2), 0)
      const j = firstDigit(x, y)
      const limit = Math.floor((log+2)/3)+t+p
      assert.equal(j, Math.floor(firstBit(x, y)/3))
      assert.ok(j < limit)
      if (j+1 === limit && shifts.tight_examples.length < 8)
        shifts.tight_examples.push({seed: n.toString(),t,p,j,limit})
      shifts.max_first_difference = Math.max(j, shifts.max_first_difference)
      shifts.comparisons++
    }
  }
}

let binaryChecks = 0
const length = 16
for (let s = 0; s < 1 << length; s++) {
  const bit = i => (s >> i) & 1
  for (let p = 1; p <= 7; p++) {
    const weight = t => {
      let sum = 0
      for (let j = 0; j < p; j++) sum += bit(t+j)
      return sum
    }
    const initial = weight(0)
    let up = 0, down = 0, changes = 0
    for (let i = 0; i+p < length; i++) {
      const a = bit(i), b = bit(i+p)
      up += Number(a < b)
      down += Number(a > b)
      changes += Number(a !== b)
      assert.equal(up+initial, down+weight(i+1))
      assert.ok(changes <= 2*up+p && changes <= 2*down+p)
      binaryChecks++
    }
  }
}
console.log(JSON.stringify({map: 'F(n)=(n>>1) XOR (n OR (2*n))',stride: 3,
  pairs: {comparisons: pairComparisons, max_first_difference: deepestPair},
  shifts, binary_windows: binaryChecks, exception: 'The all-zero seed is stationary.',
  scope: 'All comparisons are finite numerical regressions. The general arguments are in the Lean sources.'}, null, 2))
