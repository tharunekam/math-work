import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {readFileSync} from 'node:fs'

const read = relative => readFileSync(new URL(relative, import.meta.url))
const source = read('../../c00-sharpness/C00PrimitiveGuard.lean')
assert.equal(createHash('sha256').update(source).digest('hex'),
  '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b')
const rowText = source.toString().split('def rowMask')[1].split('def capacity0')[0]
const rowPairs = Array.from(rowText.matchAll(/^\s*\| (\d+) => (\d+)\s*$/gm),
  match => [Number(match[1]), Number(match[2])])
assert.deepEqual(rowPairs.map(pair => pair[0]), Array.from({length: 13}, (_, i) => i))
const rows = rowPairs.map(pair => pair[1])
const certificate = JSON.parse(read('face-half-selectors.json'))
assert.deepEqual(certificate.graph_rows, rows)

function bit(mask, i) {
  return (mask >> i) & 1
}

function cardinality(mask) {
  let count = 0
  for (; mask; mask &= mask - 1) count++
  return count
}

const pentagons = []
const edges = []
for (let i = 0; i < 13; i++) {
  assert.equal(bit(rows[i], i), 0)
  for (let j = i + 1; j < 13; j++) {
    assert.equal(bit(rows[i], j), bit(rows[j], i))
    if (bit(rows[i], j)) edges.push([i, j])
  }
}
assert.equal(edges.length, 28)
for (let mask = 0; mask < 8192; mask++) {
  if (cardinality(mask) === 5 &&
      rows.every((row, i) => !bit(mask, i) || cardinality(row & mask) === 2)) {
    pentagons.push(mask)
  }
}
assert.equal(pentagons.length, 66)
assert.deepEqual(certificate.induced_cycles, pentagons)

function orderedProduct(left, right) {
  return edges.reduce((total, [i, j]) =>
    total + left[i] * right[j] + left[j] * right[i], 0)
}

function corner(denominator, capacity) {
  assert.equal(capacity.reduce((a, b) => a + b), denominator)
  return {denominator, capacity}
}

const uniform = corner(26, Array(13).fill(2))
const cycleCorner = cycle => corner(10, rows.map((_, i) => 2 * bit(cycle, i)))
const visited = new Set()
const distinctControls = new Set()
const pointDenominators = new Map()
let checkedCoordinates = 0
let checkedMasses = 0
let checkedControls = 0
function checkTriangle(index, corners) {
  assert.equal(visited.has(index), false)
  visited.add(index)
  const indices = certificate.triangle_point_indices[index]
  assert.equal(indices.length, 3)
  const halves = indices.map(i => certificate.point_table[i])
  for (let i = 0; i < 3; i++) {
    const {denominator, capacity} = corners[i]
    const half = halves[i]
    assert.equal(half.length, 13)
    for (let v = 0; v < 13; v++) {
      assert(Number.isInteger(half[v]) && half[v] >= 0 && half[v] <= capacity[v])
      checkedCoordinates++
    }
    assert.equal(2 * half.reduce((a, b) => a + b), denominator)
    checkedMasses++
    if (pointDenominators.has(indices[i])) assert.equal(pointDenominators.get(indices[i]), denominator)
    pointDenominators.set(indices[i], denominator)
    for (let j = 0; j < 3; j++) {
      assert(25 * orderedProduct(half, halves[j]) <= denominator * corners[j].denominator)
      checkedControls++
      distinctControls.add([Math.min(indices[i], indices[j]), Math.max(indices[i], indices[j])].join(','))
    }
  }
}

let routeIndex = 0
const splitPairs = []
for (let i = 0; i < pentagons.length; i++) {
  for (const second of pentagons.slice(i + 1)) {
    const first = pentagons[i]
    const route = certificate.pair_routes[routeIndex++]
    assert.deepEqual(route.slice(0, 2), [first, second])
    const left = cycleCorner(first)
    const right = cycleCorner(second)
    if (route.length === 3) {
      checkTriangle(route[2], [uniform, left, right])
    } else {
      assert.equal(route.length, 4)
      const middle = corner(20, left.capacity.map((v, k) => v + right.capacity[k]))
      checkTriangle(route[2], [uniform, left, middle])
      checkTriangle(route[3], [uniform, middle, right])
      splitPairs.push([first, second])
    }
  }
}
assert.equal(routeIndex, certificate.pair_routes.length)
assert.equal(routeIndex, 2145)
assert.equal(visited.size, 2147)
assert.equal(visited.size, certificate.triangle_point_indices.length)
assert.equal(pointDenominators.size, certificate.point_table.length)
assert.deepEqual(splitPairs, [[118, 1936], [790, 1264]])
assert.equal(checkedMasses, 6441)
assert.equal(checkedCoordinates, 83733)
assert.equal(checkedControls, 19323)
console.log(JSON.stringify({induced_pentagons: pentagons.length, faces: routeIndex,
  triangles: visited.size, distinct_half_vectors: pointDenominators.size,
  unordered_vector_products: distinctControls.size, half_masses: checkedMasses,
  coordinate_bounds: checkedCoordinates, ordered_controls: checkedControls, split_pairs: splitPairs}))
