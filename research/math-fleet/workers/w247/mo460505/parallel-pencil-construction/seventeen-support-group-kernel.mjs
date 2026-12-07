import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { enumerateSignedColumns } from './seventeen-support-global-interchange.mjs'
import { ternary } from './paley-parallel.mjs'
function fixedHalves(base, v) {
  const at = base.flatMap((b, h) => ((b >> v) & 1 ? [h] : [])),
    U = []
  if (at.length !== 12) throw Error('12 occurrences')
  for (let s = 0; s < 4096; s += 2) {
    const z = at.filter((_, k) => (s >> k) & 1)
    if (z.length !== 6) continue
    if (
      Array.from({ length: 11 }, (_, i) => i).some(
        (i) => i !== v && z.filter((h) => (base[h] >> i) & 1).length !== 3,
      )
    )
      continue
    U.push(z.reduce((m, h) => m + 2 ** h, 0))
  }
  return U
}
function completeFixed(base, v, z, S) {
  const out = base.flatMap((b, h) =>
    [0, 1].map((e) =>
      Array.from({ length: 11 }, (_, i) => i)
        .filter((i) => (b >> i) & 1)
        .map((i) => 2 * i + (i === v ? (z >> h) & 1 : ((S[i] >> h) & 1) ^ e)),
    ),
  )
  const masks = out.map((r) => r.reduce((s, i) => s + (1 << i), 0))
  const pc = (x) => {
    x -= (x >>> 1) & 0x55555555
    x = (x & 0x33333333) + ((x >>> 2) & 0x33333333)
    return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
  }
  for (let h = 0; h < 44; h++)
    for (let k = 0; k < h; k++) if (pc(masks[h] & masks[k]) > 3) return null
  return out
}
function groupOfNormal(R) {
  const cols = Array.from({ length: 11 }, (_, i) =>
      R.reduce((s, b, j) => s + (((b >> i) & 1) << j), 0),
    ),
    G = [],
    r = []
  function perm(left) {
    if (left.length) {
      for (const v of left) {
        r.push(v)
        perm(left.filter((x) => x !== v))
        r.pop()
      }
      return
    }
    const dest = cols.map((v) =>
      r.reduce((s, i, j) => s + (((v >> j) & 1) << i), 0),
    )
    const p = []
    function inject(i) {
      if (i === 11) {
        G.push(p.slice())
        return
      }
      for (let j = 0; j < 11; j++)
        if (cols[j] === dest[i] && !p.includes(j)) {
          p.push(j)
          inject(i + 1)
          p.pop()
        }
    }
    inject(0)
  }
  perm(R.map((_, i) => i))
  return G
}
function ternaryObstruction(rows) {
  const O = Array.from({ length: 22 }, () =>
    Array.from({ length: 22 }, () => []),
  )
  for (const [h, r] of rows.entries())
    for (let b = 0; b < 6; b++)
      for (let a = 0; a < b; a++) O[r[a]][r[b]].push(h)
  const z = ternary({ rows, O })
  if (z.zero) return { d: z.d, forcedEquality: true }
  let least = 220
  for (let a = 1; a < 3 ** z.d; a++) {
    const v = z.basis.map((_, j) => Math.floor(a / 3 ** j) % 3)
    const bad = z.forms.filter(
      (f) => f.reduce((m, b, j) => m + b * v[j], 0) % 3 === 0,
    ).length
    least = Math.min(least, bad)
  }
  assert(least > 0)
  return { d: z.d, forcedEquality: false, least }
}
const models = JSON.parse(
  readFileSync(
    new URL('./seventeen-support-classification.json', import.meta.url),
  ),
).models
const groups = Array.from({ length: 11 }, (_, i) => i)
const outputs = []
const selected = process.argv[2] === undefined ? null : Number(process.argv[2])
let task = 0
for (const T of models) {
  const symmetric = groupOfNormal(T.common),
    seen = new Set(),
    base = [...T.common, ...T.common, ...T.left, ...T.right]
  for (const v of groups)
    if (!seen.has(v)) {
      const orbit = new Set(symmetric.map((g) => g[v]))
      for (const x of orbit) seen.add(x)
      const id = task++
      if (selected !== null && id !== selected) continue
      const H = fixedHalves(base, v),
        order = groups.filter((x) => x !== v),
        cache = new Map(),
        dimensions = {},
        noSingleEquality = {}
      let raw = 0
      const scan = enumerateSignedColumns(base, order, 15000000, (S) => {
        for (const m of H) {
          const rows = completeFixed(base, v, m, S)
          if (!rows) continue
          raw++
          const key = rows
            .map((r) => r.reduce((b, i) => b + (1 << i), 0))
            .sort((a, b) => a - b)
            .join(',')
          if (cache.has(key)) continue
          const q = ternaryObstruction(rows)
          cache.set(key, 1)
          dimensions[q.d] = (dimensions[q.d] || 0) + 1
          if (!q.forcedEquality) {
            const k = q.d + '/' + q.least
            noSingleEquality[k] = (noSingleEquality[k] || 0) + 1
          }
        }
      })
      assert(!scan.stop)
      outputs.push({
        id,
        arrangement: T.supportAutomorphisms,
        fixedGroup: v,
        orbitSize: orbit.size,
        fixedSplits: H.length,
        scan,
        raw,
        distinct: cache.size,
        dimensions,
        noSingleEquality,
      })
    }
}
assert.equal(task, 5)
console.log(JSON.stringify(outputs, null, 2))
