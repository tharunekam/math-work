// MO-364725, W112 generation 2.
// A genuine simplicial tetrahedral 2+2 split with no unit after simply
// discarding one of the four original ridge rows. All numbers below are
// computed from sorted physical simplices and their oriented boundaries.
// The coarse complex is a cone and has a different identity unit minor.
// The base has a distinguished triangle and two disks whose directed
// outer-edge counts on that triangle are (1,4,4) and (0,3,4). Quotienting
// by the interior disk tree rows gives boundary points (0,0), (1,0),
// (4,3), (4,4). A forest splitting the four new cells 2+2 selects their
// horizontal and vertical unit differences. The four coarse triangles of
// these points have normalized areas 3, 4, 4 and 3.
// Run with node gen2/StellarSplitWitness.js.
'use strict'

function assert(ok, message) {
  if (!ok) throw new Error(message)
}
function sorted(face) { return [...face].sort((a, b) => a - b) }
function key(face) { return sorted(face).join(',') }
function facets(face) {
  return face.map((_, i) => face.filter((_, j) => i !== j))
}

let nextVertex = 4
const marked = [[0, 1], [1, 2], [2, 0]]
function disk(multiplicities) {
  // For each traversal u -> v, make a closed walk 3 -> u -> v -> 3.
  const outer = []
  for (let j = 0; j < 3; ++j) {
    for (let t = 0; t < multiplicities[j]; ++t) {
      outer.push(3, ...marked[j])
    }
  }
  const inner = outer.map(() => nextVertex++)
  const hub = nextVertex++
  const triangles = []
  for (let i = 0; i < outer.length; ++i) {
    const j = (i + 1) % outer.length
    triangles.push(sorted([outer[i], outer[j], inner[i]]))
    triangles.push(sorted([outer[j], inner[j], inner[i]]))
    triangles.push(sorted([hub, inner[i], inner[j]]))
  }
  // Pick row edges of a tree in the connected dual graph of the cut-open disk.
  const incidence = new Map()
  for (let i = 0; i < triangles.length; ++i) {
    for (const edge of facets(triangles[i])) {
      if (edge.every(v => v < 4)) continue
      const k = key(edge)
      if (!incidence.has(k)) incidence.set(k, {edge, cells: []})
      incidence.get(k).cells.push(i)
    }
  }
  const adjacency = triangles.map(() => [])
  for (const {edge, cells} of incidence.values()) {
    assert(cells.length === 2, 'irregular interior disk edge')
    const [u, v] = cells
    adjacency[u].push([v, edge])
    adjacency[v].push([u, edge])
  }
  const queue = [0], seen = new Set(queue), tree = []
  for (let k = 0; k < queue.length; ++k) {
    for (const [v, edge] of adjacency[queue[k]]) {
      if (seen.has(v)) continue
      seen.add(v)
      queue.push(v)
      tree.push(edge)
    }
  }
  assert(seen.size === triangles.length, 'disk dual graph disconnected')
  return {triangles, tree}
}

function physicalDet(rows, top) {
  const n = rows.length
  assert(n === top.length, 'nonsquare')
  const index = new Map(rows.map((row, i) => [key(row), i]))
  assert(index.size === n, 'repeated row')
  assert(new Set(top.map(key)).size === n, 'repeated top simplex')
  const matrix = Array.from({length: n}, () => Array(n).fill(0n))
  for (let j = 0; j < n; ++j) {
    const face = sorted(top[j])
    facets(face).forEach((ridge, i) => {
      const r = index.get(key(ridge))
      if (r !== undefined) matrix[r][j] = i % 2 ? -1n : 1n
    })
  }
  let divisor = 1n, sign = 1n
  for (let k = 0; k + 1 < n; ++k) {
    let p = k
    while (p < n && matrix[p][k] === 0n) ++p
    if (p === n) return 0n
    if (p !== k) {
      const previous = matrix[k]
      matrix[k] = matrix[p]
      matrix[p] = previous
      sign = -sign
    }
    const pivot = matrix[k][k]
    for (let i = k + 1; i < n; ++i) {
      for (let j = k + 1; j < n; ++j) {
        const value = pivot * matrix[i][j] - matrix[i][k] * matrix[k][j]
        assert(value % divisor === 0n, 'nonexact Bareiss division')
        matrix[i][j] = value / divisor
      }
    }
    divisor = pivot
  }
  return sign * matrix[n - 1][n - 1]
}

const A = disk([1, 4, 4]), B = disk([0, 3, 4])
const apex = nextVertex++, stellar = nextVertex++
const cone = face => sorted([...face, apex])
const t = [0, 1, 2]
const base = [t, ...A.triangles, ...B.triangles]
const coarse = base.map(cone)
const fixed = [...A.tree, ...B.tree].map(cone)
const boundary = [t, ...marked.map(cone)]
const coarseDets = boundary.map((_, skip) =>
  physicalDet([...fixed, ...boundary.filter((_, i) => i !== skip)], coarse))
const refined = [...boundary.map(r => sorted([...r, stellar])), ...coarse.slice(1)]
const internal = [[0, 1], [2, 3]].map(([i, j]) =>
  sorted([stellar, ...boundary[i].filter(v => boundary[j].includes(v))]))
const fineDet = physicalDet([...fixed, ...internal, ...boundary], refined)
const identityDet = physicalDet(base, coarse)
const abs = value => value < 0n ? -value : value
assert(coarseDets.map(abs).sort().join(',') === '3,3,4,4', 'unexpected coarse minors')
assert(abs(fineDet) === 1n && abs(identityDet) === 1n, 'expected two unit witnesses')
const receipt = {
  coarseTopFacets: coarse.length, refinedTopFacets: refined.length,
  fixedDiskTreeRows: fixed.length, coarseDets: coarseDets.map(String),
  fineDet: String(fineDet), otherCoarseIdentityDet: String(identityDet)
}
console.log(JSON.stringify(receipt))
