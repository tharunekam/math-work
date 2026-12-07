import { readFileSync } from 'node:fs'
import { parseKaski, subgroups } from './catalogue.mjs'
import { lift } from './model.mjs'

function invariantSystems(p) {
  const pts = Array.from({ length: 13 }, (_, i) => i),
    members = (u) => pts.filter((i) => (u >> i) & 1)
  const tr = (u) => pts.reduce((v, i) => v | (((u >> i) & 1) << p[i]), 0)
  function orbit(u) {
    const A = [u]
    for (let v = tr(u); v !== u; v = tr(v)) A.push(v)
    return A
  }
  const pairs = new Map()
  let m = 0
  for (let i = 0; i < 13; i++)
    for (let j = 0; j < i; j++) {
      const q = (1 << i) | (1 << j)
      if (!pairs.has(q)) {
        for (const v of orbit(q)) pairs.set(v, m)
        m++
      }
    }
  const inc = Array.from({ length: m }, () => [])
  for (let i = 0; i < 13; i++)
    for (let j = 0; j < i; j++)
      for (let k = 0; k < j; k++) {
        const q = (1 << i) | (1 << j) | (1 << k),
          H = orbit(q)
        if (Math.min(...H) !== q) continue
        const P = new Set()
        for (const h of H) {
          const r = members(h)
          for (let a = 0; a < 3; a++)
            for (let b = 0; b < a; b++) P.add((1 << r[a]) | (1 << r[b]))
        }
        if (P.size !== 3 * H.length) continue
        const columns = [...new Set([...P].map((z) => pairs.get(z)))],
          C = columns.reduce((s, c) => s | (1n << BigInt(c)), 0n)
        for (const c of columns) inc[c].push({ C, H })
      }
  const results = [],
    full = (1n << BigInt(m)) - 1n,
    stack = []
  function search(used) {
    if (used === full) {
      results.push(stack.flatMap((o) => o.H).sort((a, b) => a - b))
      return
    }
    let M = null
    for (let c = 0; c < m; c++)
      if (!((used >> BigInt(c)) & 1n)) {
        const opts = inc[c].filter((o) => !(o.C & used))
        if (!opts.length) return
        if (!M || M.length > opts.length) M = opts
      }
    for (const o of M) {
      stack.push(o)
      search(used | o.C)
      stack.pop()
    }
  }
  search(0n)
  return results
}

function arbitraryMatchings(blocks, p, systems, visit) {
  const fix = p
      .map((v, i) => [v, i])
      .filter(([v, i]) => v === i)
      .map((t) => t[0]),
    canon = [...fix]
  for (let i = 0; i < 13; i++)
    if (!canon.includes(i)) {
      let z = i
      do {
        canon.push(z)
        z = p[z]
      } while (z !== i)
    }
  if (new Set(canon).size !== 13) throw Error('wrong cycles')
  const points = Array.from({ length: 13 }, (_, i) => i)
  const B = blocks.map((b) =>
      b.reduce((m, x) => m | (1 << canon.indexOf(x)), 0),
    ),
    supporting = new Int32Array(8192)
  for (const [k, s] of B.entries()) {
    const r = points.filter((i) => (s >> i) & 1)
    for (let a = 0; a < 6; a++)
      for (let b = 0; b < a; b++)
        for (let c = 0; c < b; c++)
          supporting[(1 << r[a]) | (1 << r[b]) | (1 << r[c])] |= 1 << k
  }
  let pending = 0,
    matched = 0,
    multiplicity = 0
  const rows = Array(26)
  const pop = (x) => {
    let n = 0
    for (; x; x &= x - 1) n++
    return n
  }
  for (const P of systems) {
    const domains = P.map((h) => supporting[h])
    if (domains.includes(0)) continue
    pending++
    let first = true
    function dfs(groups, columns) {
      if (!groups) {
        if (first) {
          matched++
          first = false
        }
        multiplicity++
        visit?.(rows, B, P)
        return
      }
      let M = 0,
        who = -1,
        best = 27
      for (let g = groups; g; g &= g - 1) {
        const i = 31 - Math.clz32(g & -g),
          d = domains[i] & columns,
          h = pop(d)
        if (!h) return
        if (h < best) {
          M = d
          who = i
          best = h
        }
      }
      for (let u = M; u; u &= u - 1) {
        const bit = u & -u,
          j = 31 - Math.clz32(bit)
        rows[j] = P[who]
        dfs(groups ^ (1 << who), columns ^ bit)
      }
    }
    dfs((1 << 26) - 1, (1 << 26) - 1)
  }
  return { pending, matched, multiplicity }
}

function fixedSupportKernel(supports) {
  const inv = [0, 1, 3, 2, 4],
    pts = Array.from({ length: 13 }, (_, i) => i)
  const B = supports.map((m) => pts.filter((i) => (m >> i) & 1)),
    pair = (x, y) => (x > y ? (x * (x - 1)) / 2 + y : (y * (y - 1)) / 2 + x)
  const matrix = Array.from({ length: 78 }, () => new Uint8Array(156))
  for (const [h, row] of B.entries())
    for (const [a, x] of row.entries())
      for (const y of row)
        if (y !== x) matrix[pair(x, y)][6 * h + a] = x > y ? 1 : 4
  const rowOf = new Int16Array(156).fill(-1),
    pivot = []
  for (let a = 0; a < 6; a++)
    for (let h = 0; h < 26; h++) {
      const j = 6 * h + a,
        k = pivot.length
      let i = k
      while (i < 78 && !matrix[i][j]) i++
      if (i === 78) continue
      ;[matrix[k], matrix[i]] = [matrix[i], matrix[k]]
      const r = matrix[k],
        s = inv[r[j]]
      for (let l = 0; l < 156; l++) r[l] = (r[l] * s) % 5
      for (let t = 0; t < 78; t++)
        if (t !== k && matrix[t][j]) {
          const b = 5 - matrix[t][j],
            z = matrix[t]
          for (let l = 0; l < 156; l++) z[l] = (z[l] + b * r[l]) % 5
        }
      pivot.push(j)
      rowOf[j] = k
    }
  const scratch = Array.from({ length: 78 }, () => new Uint8Array(78)),
    subPivot = new Int16Array(78),
    select = new Uint8Array(156)
  return function scan(heavy) {
    select.fill(0)
    const rest = []
    for (let h = 0; h < 26; h++)
      for (let a = 0; a < 6; a++)
        if (!((heavy[h] >> B[h][a]) & 1)) {
          const j = 6 * h + a
          select[j] = 1
          if (rowOf[j] < 0) rest.push(j)
        }
    const gaps = []
    for (let i = 0; i < pivot.length; i++) if (!select[pivot[i]]) gaps.push(i)
    const u = rest.length,
      v = gaps.length
    for (let i = 0; i < v; i++)
      for (let j = 0; j < u; j++) scratch[i][j] = matrix[gaps[i]][rest[j]]
    subPivot.fill(-1)
    let k = 0
    for (let j = 0; j < u && k < v; j++) {
      let i = k
      while (i < v && !scratch[i][j]) i++
      if (i === v) continue
      ;[scratch[k], scratch[i]] = [scratch[i], scratch[k]]
      const r = scratch[k],
        s = inv[r[j]]
      for (let l = j + 1; l < u; l++) r[l] = (r[l] * s) % 5
      for (let t = k + 1; t < v; t++)
        if (scratch[t][j]) {
          const b = 5 - scratch[t][j],
            z = scratch[t]
          for (let l = j + 1; l < u; l++) z[l] = (z[l] + b * r[l]) % 5
        }
      subPivot[j] = k++
    }
    const d = u - k
    if (!d) return { d, possible: false }
    const F = Array(u)
    let next = 0
    for (let j = u - 1; j >= 0; j--) {
      const v = new Uint8Array(d)
      if (subPivot[j] < 0) v[next++] = 1
      else {
        const t = scratch[subPivot[j]]
        for (let i = j + 1; i < u; i++)
          if (t[i])
            for (let a = 0; a < d; a++) v[a] = (v[a] + t[i] * F[i][a]) % 5
        if (!v.some((a) => a)) return { d, possible: false }
        for (let a = 0; a < d; a++) v[a] = (5 - v[a]) % 5
      }
      F[j] = v
    }
    for (let i = 0; i < pivot.length; i++)
      if (select[pivot[i]]) {
        const v = new Uint8Array(d),
          t = matrix[i]
        for (let j = 0; j < u; j++)
          if (t[rest[j]])
            for (let a = 0; a < d; a++) v[a] = (v[a] + t[rest[j]] * F[j][a]) % 5
        if (!v.some((a) => a)) return { d, possible: false }
      }
    return { d, possible: true }
  }
}

function liftedMatchings(record, permutation, systems) {
  const points = Array.from({ length: 13 }, (_, i) => i),
    histogram = {},
    solutions = []
  let checked = 0,
    linear = null
  const counts = arbitraryMatchings(
    record.B,
    permutation,
    systems,
    (heavy, blocks) => {
      if (!linear) linear = fixedSupportKernel(blocks)
      const q = linear(heavy)
      histogram[q.d] = (histogram[q.d] || 0) + 1
      if (!q.possible) return
      checked++
      const rows = heavy.map((h, i) => ({
        H: points.filter((j) => (h >> j) & 1),
        T: points.filter((j) => ((blocks[i] ^ h) >> j) & 1),
      }))
      const z = lift(rows)
      if (z.d !== q.d) throw Error('column contraction changed rank')
      if (z.table) solutions.push({ rows, table: z.table })
    },
  )
  return { ...counts, histogram, checked, solutions }
}

const [file, primeText, mode = 'count', startText, endText] =
  process.argv.slice(2)
const prime = Number(primeText),
  start = Number(startText || 1),
  end = Number(endText || Infinity)
if (!file || ![2, 3, 13].includes(prime) || !['count', 'lift'].includes(mode))
  throw Error(
    'expected a Kaski group-order file, prime 2/3/13, count/lift and optional index range',
  )
const models = new Map()
const raw = readFileSync(file, 'utf8')
const dim = Array.from({ length: 13 }, (_, i) => i)
const records = file.endsWith('.json')
  ? JSON.parse(raw).map(([id, G, masks]) => ({
      id,
      G,
      B: masks.map((m) => dim.filter((i) => (m >> i) & 1)),
    }))
  : parseKaski(raw)
for (const record of records.filter((d) => d.id >= start && d.id <= end)) {
  const result = []
  for (const p of subgroups(record.G, prime).reps) {
    const fixed = p.filter((x, i) => x === i).length
    if (
      !(
        (prime === 2 && [1, 3].includes(fixed)) ||
        (prime === 3 && fixed === 1) ||
        (prime === 13 && !fixed)
      )
    ) {
      result.push({ p, fixed, systems: 0, matched: 0, multiplicity: 0 })
      continue
    }
    if (!models.has(fixed)) {
      const standard = p.map((_, i) =>
        i < fixed
          ? i
          : fixed +
            prime * Math.floor((i - fixed) / prime) +
            ((i - fixed + 1) % prime),
      )
      models.set(fixed, invariantSystems(standard))
    }
    const systems = models.get(fixed)
    const counts =
      mode === 'count'
        ? arbitraryMatchings(record.B, p, systems)
        : liftedMatchings(record, p, systems)
    result.push({ p, fixed, systems: systems.length, ...counts })
  }
  console.log(JSON.stringify({ id: record.id, result }))
}
