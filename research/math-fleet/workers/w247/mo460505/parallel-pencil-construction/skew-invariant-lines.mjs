import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { problem, equivSigns, fromSign } from './paley-parallel.mjs'
function pencilCovers(rows, x) {
  const pencil = rows.filter((r) => r.includes(x))
  if (pencil.length !== 12) throw Error('pencil size')
  const groups = Array.from({ length: 11 }, (_, i) => i).filter(
    (g) => g !== x >> 1,
  )
  const cols = groups
    .flatMap((g) => [2 * g, 2 * g + 1])
    .map((v) =>
      pencil.reduce((sum, r, i) => sum | (r.includes(v) ? 1 << i : 0), 0),
    )
  const halves = new Map(),
    words = []
  function half(g, end, syndrome, w, k, emit) {
    if (g === end) return emit(syndrome, w, k)
    half(g + 1, end, syndrome, w, k, emit)
    for (let h = 0; h < 2; h++)
      half(
        g + 1,
        end,
        syndrome ^ cols[2 * g + h],
        w + (1 << (2 * g + h)),
        k + 1,
        emit,
      )
  }
  half(0, 5, 0, 0, 0, (s, w, k) => {
    if (!halves.has(s)) halves.set(s, [])
    halves.get(s).push([w, k])
  })
  half(5, 10, 0, 0, 0, (s, w, k) => {
    for (const [v, j] of halves.get(s) || [])
      if (k + j >= 4 && (k + j) % 2 === 0) words.push({ w: v | w, k: k + j })
  })
  words.sort((a, b) => a.w - b.w)
  const pairs = new Map()
  for (let i = 0; i < words.length; i++)
    for (let j = i; j < words.length; j++) {
      const d = words[i].w ^ words[j].w
      if (!pairs.has(d)) pairs.set(d, [])
      pairs.get(d).push([i, j])
    }
  const result = [],
    seen = new Set()
  for (const pairsWithSum of pairs.values())
    for (const [i, j] of pairsWithSum)
      for (const [k, l] of pairsWithSum) {
        if (j > k) continue
        const choices = [i, j, k, l].map((v) => words[v]),
          q = choices.map((o) => o.w)
        if (q[0] & q[1] & q[2] & q[3]) continue
        const union = q.reduce((a, b) => a | b, 0)
        if (((union | (union >> 1)) & 0x55555) !== 0x55555) continue
        const rem = choices.map((v) => (10 - v.k) / 2),
          edges = [],
          counts = q.map(() => Array(22).fill(0))
        for (let g = 0; g < 10; g++) {
          const members = []
          for (let h = 0; h < 4; h++) {
            const bits = (q[h] >> (2 * g)) & 3
            if (bits) {
              if (bits === 3) throw Error('two odd counts')
              counts[h][2 * groups[g] + bits - 1] = 1
              members.push(h)
            }
          }
          if (members.length === 2) edges.push([g, ...members])
          else if (members.length !== 4) throw Error('group incidence')
        }
        function fill(e) {
          if (e === edges.length) {
            if (rem.some((n) => n)) return
            if (
              counts.some((c) =>
                pencil.some((r) => r.reduce((s, v) => s + c[v], 0) > 6),
              )
            )
              return
            const key = counts
              .map((c) => c.join(''))
              .sort()
              .join('/')
            if (!seen.has(key)) {
              seen.add(key)
              result.push(counts.map((c) => c.slice()))
            }
            return
          }
          const [g, a, b] = edges[e]
          for (const h of [a, b])
            if (rem[h]) {
              const v = 2 * groups[g] + (counts[h][2 * groups[g]] ? 1 : 0)
              rem[h]--
              counts[h][v] = 2
              fill(e + 1)
              counts[h][v] = 0
              rem[h]++
            }
        }
        fill(0)
      }
  return result
}

function skewPairFits(rows, x, y, A, B) {
  const shared = rows.filter((r) => r.includes(x) && r.includes(y))
  if (shared.length !== 3) throw Error('cross-pair multiplicity')
  for (const u of A)
    if (u[y])
      for (const v of B)
        if (v[x]) {
          const lo = u.map((a, i) => Math.max(0, a + v[i] - 2)),
            hi = u.map((a, i) => Math.min(a, v[i]))
          if (
            lo.reduce((a, b) => a + b, 0) > 3 ||
            hi.reduce((a, b) => a + b, 0) < 3
          )
            continue
          const choices = shared.map((r) => r.filter((i) => hi[i]))
          if (choices.some((r) => !r.length)) continue
          const counts = Array(22).fill(0)
          function match(t) {
            if (t === 3) return counts.every((a, i) => a >= lo[i])
            for (const v of choices[t])
              if (counts[v] < hi[v]) {
                counts[v]++
                if (match(t + 1)) return true
                counts[v]--
              }
            return false
          }
          if (match(0)) return true
        }
  return false
}

function compatibleGroups(rows) {
  const C = Array.from({ length: 11 }, (_, g) =>
    [2 * g, 2 * g + 1].flatMap((x) =>
      pencilCovers(rows, x).map((A) => ({ x, A })),
    ),
  )
  const initial = C.map((a) => a.length)
  if (initial.some((n) => !n)) return { reason: 'empty group', initial }
  const cache = new Map()
  function fit(x, i, y, j) {
    if (x > y) return fit(y, j, x, i)
    const key = ((x * 11 + y) * 1024 + i) * 1024 + j
    if (i >= 1024 || j >= 1024) throw Error('cache bound')
    if (cache.has(key)) return cache.get(key)
    const a = C[x][i],
      b = C[y][j],
      res = skewPairFits(rows, a.x, b.x, a.A, b.A)
    cache.set(key, res)
    return res
  }
  const domain = C.map((a) => a.map((_, i) => i))
  let change = true
  while (change) {
    change = false
    const order = domain
      .map((v, j) => [v.length, j])
      .sort((a, b) => a[0] - b[0])
      .map((v) => v[1])
    for (const x of order) {
      const v = domain[x].filter((i) =>
        order.every((y) => x === y || domain[y].some((j) => fit(x, i, y, j))),
      )
      if (!v.length) return { reason: 'incompatible groups', initial }
      if (v.length < domain[x].length) {
        domain[x] = v
        change = true
      }
    }
  }
  return { reason: 'survives', initial, final: domain.map((v) => v.length) }
}
const physical = JSON.parse(
  readFileSync(
    new URL('./physical-minimum-direct-receipt.json', import.meta.url),
  ),
)
const P = problem(),
  identity = Array.from({ length: 11 }, (_, i) => i),
  result = []
for (const cls of physical.tested.filter((c) => c.signs)) {
  const hist = {}
  for (const sign of equivSigns(P, cls.palette, identity).signs) {
    const a = compatibleGroups(fromSign(P, cls.palette, sign).rows)
    hist[a.reason] = (hist[a.reason] || 0) + 1
  }
  assert(!hist.survives)
  result.push({ palette: cls.palette, signs: cls.signs, hist })
}
const cyclic = JSON.parse(
  readFileSync(new URL('./cyclic-binary-shadow-receipt.json', import.meta.url)),
)
const cyclicHist = {}
for (const cls of cyclic.classes) {
  const rows = cls.baseMasks.flatMap((mask) =>
    Array.from({ length: 11 }, (_, t) =>
      Array.from({ length: 22 }, (_, v) => v).filter(
        (v) => (mask >> (2 * (((v >> 1) - t + 11) % 11) + (v & 1))) & 1,
      ),
    ),
  )
  const a = compatibleGroups(rows)
  cyclicHist[a.reason] = (cyclicHist[a.reason] || 0) + 1
}
assert(!cyclicHist.survives)
console.log(JSON.stringify({ paley: result, cyclic: cyclicHist }, null, 2))
