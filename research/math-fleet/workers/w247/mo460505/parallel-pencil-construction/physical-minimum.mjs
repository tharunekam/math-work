import assert from 'node:assert/strict'
import { problem, biplaneAut, equivSigns, fromSign, ternary } from './paley-parallel.mjs'
function paletteActions(P, aut) {
  const { B, T } = P,
    key = new Map(B.map((r, i) => [r.join(), i])),
    tag = (t) => {
      const a = []
      return t
        .map((v) => {
          if (!a.includes(v)) a.push(v)
          return a.indexOf(v)
        })
        .join('')
    },
    tid = new Map(T.map((t, i) => [tag(t), i]))
  return aut.map((v) =>
    B.map((b) => {
      const images = b.map((x) => v[x]),
        dest = images.slice().sort((a, b) => a - b),
        cols = dest.map((x) => images.indexOf(x))
      return { b: key.get(dest.join()), t: T.map((t) => tid.get(tag(cols.map((k) => t[k])))) }
    }),
  )
}
// Generate the local matrices at group 0, then transport their row signatures to every group.
function admissibleLocalMatrices(P, aut) {
  const B = P.B.filter((r) => r.includes(0)),
    J = Array.from({ length: 10 }, (_, j) => j + 1),
    cols = J.map((v) => B.reduce((s, r, k) => (r.includes(v) ? s | (1 << k) : s), 0)),
    choices = cols.map((c) => [c, ...[1, 2, 4, 8, 16, 32].filter((w) => w & c)])
  const used = Array(6).fill(0),
    rows = Array(6).fill(0),
    codes = []
  const encode = B.map((b) => {
    const five = b.filter((x) => x),
      h = new Map()
    for (let s = 0; s < 32; s++)
      if (s.toString(2).split('1').length <= 3) {
        const m = five.reduce((w, v, j) => ((s >> j) & 1 ? w | (1 << (v - 1)) : w), 0)
        h.set(m, h.size)
      }
    return h
  })
  function visit(j) {
    if (j === 10) {
      const span = [0]
      for (const r of rows) {
        const n = span.length
        for (let h = 0; h < n; h++) {
          const v = span[h] ^ r
          if (v && !(v & (v - 1))) return
          span.push(v)
        }
      }
      const code = rows.reduce((w, m, b) => {
        const full = B[b].reduce((s, v) => (v ? s | (1 << (v - 1)) : s), 0)
        return w + encode[b].get(full ^ m) * 16 ** b
      }, 0)
      codes.push(code)
      return
    }
    for (const z of choices[j]) {
      const x = z ^ cols[j]
      if (used.some((v, i) => v === 2 && (x >> i) & 1)) continue
      for (let i = 0; i < 6; i++) {
        if ((x >> i) & 1) used[i]++
        if ((z >> i) & 1) rows[i] |= 1 << j
      }
      visit(j + 1)
      for (let i = 0; i < 6; i++) {
        if ((x >> i) & 1) used[i]--
        if ((z >> i) & 1) rows[i] ^= 1 << j
      }
    }
  }
  visit(0)
  assert.equal(codes.length, 15434)
  const sites = Array.from({ length: 11 }, (_, i) => {
    const g = aut.find((h) => h[i] === 0),
      out = []
    for (const [b, r] of P.B.entries()) {
      if (!r.includes(i)) continue
      const v = r.map((j) => g[j]),
        sig = v
          .slice()
          .sort((a, b) => a - b)
          .join(),
        pos = B.findIndex((h) => h.join() === sig),
        a = r.indexOf(i),
        code = P.T.map((t) => {
          const w = v.reduce((m, h, k) => (k !== a && t[k] === t[a] ? m | (1 << (h - 1)) : m), 0),
            u = encode[pos].get(w)
          if (u === undefined) throw Error('bad projection')
          return u << (4 * pos)
        })
      out.push({ b, pos, code })
    }
    return out
  })
  return { codes, sites }
}
// For any three or more fixed rows, record every permitted value in each remaining row.
function partialMatrixTables(codes) {
  const M = Array(64).fill(null)
  for (let mask = 0; mask < 63; mask++) {
    const p = [],
      q = []
    for (let j = 0; j < 6; j++) ((mask >> j) & 1 ? p : q).push(j)
    if (p.length < 3) continue
    const table = new Uint16Array((1 << (4 * p.length)) * q.length)
    for (const v of codes) {
      let h = 0
      for (const i of p) h = 16 * h + ((v >> (4 * i)) & 15)
      for (let k = 0; k < q.length; k++) table[h * q.length + k] |= 1 << ((v >> (4 * q[k])) & 15)
    }
    M[mask] = { p, q, table }
  }
  return M
}
function transportLocalMatrices(I) {
  return I.map((col) => {
    const rows = Array(6)
    for (const o of col) {
      const base = Array.from({ length: 16 }, () => [0, 0, 0])
      for (let i = 0; i < 85; i++) base[o.code[i] >> (4 * o.pos)][i >>> 5] |= 1 << i % 32
      rows[o.pos] = { ...o, base, cache: new Map() }
    }
    return rows
  })
}
// Intersect domains using the 55 group-pair parities and all eleven physical local tables.
function countPhysicalPalettes(P, G, start, limit, I, S, U, direct) {
  const { B, T } = P,
    K = 85,
    all = [-1, -1, (1 << 21) - 1],
    E = []
  for (let j = 0; j < 11; j++)
    for (let i = 0; i < j; i++) {
      const s = []
      for (const [b, row] of B.entries()) {
        const a = row.indexOf(i),
          v = row.indexOf(j)
        if (a < 0 || v < 0) continue
        let same = [0, 0, 0]
        for (let r = 0; r < K; r++) if (T[r][a] === T[r][v]) same[r >>> 5] |= 1 << r % 32
        s.push([3 * b, ...same])
      }
      E.push(s)
    }
  const pc = (x) => {
    x = x - ((x >>> 1) & 1431655765)
    x = (x & 858993459) + ((x >>> 2) & 858993459)
    return (((x + (x >>> 4)) & 252645135) * 16843009) >>> 24
  }
  const d = new Int32Array(33)
  for (let b = 0; b < 11; b++) d.set(all, 3 * b)
  for (const [i, v] of start) {
    d.fill(0, 3 * i, 3 * i + 3)
    d[3 * i + (v >>> 5)] = 1 << v % 32
  }
  // Lexicographic root. Every completed orbit has an image whose first (fixed) palette is least.
  const root = start.find((p) => p[0] === 0)
  if (root)
    for (const h of G) {
      const b = h.findIndex((o) => o.b === 0),
        map = h[b].t
      for (let i = 0; i < K; i++) if (map[i] < root[1]) d[3 * b + (i >>> 5)] &= ~(1 << i % 32)
    }
  const rawMatrices = direct ? Array.from({ length: 11 }, (_, i) =>
    B.flatMap((row, b) => {
      const k = row.indexOf(i)
      if (k < 0) return []
      return [{ b, words: T.map(t => row.reduce((mask, j, h) =>
        t[k] === t[h] ? mask : mask | (1 << j), 0)) }]
    })) : []
  const hit = []
  let nodes = 0,
    complete = 0,
    stop = false
  function solve(d, checked) {
    if (++nodes > limit) {
      stop = true
      return
    }
    for (;;) {
      let edit = false
      for (const s of E) {
        let weight = 0,
          free = 0,
          last
        for (let j = 0; j < 3; j++) {
          const v = s[j],
            k = v[0],
            a = d[k],
            b = d[k + 1],
            c = d[k + 2],
            yes = (a & v[1]) | (b & v[2]) | (c & v[3]),
            no = (a & ~v[1]) | (b & ~v[2]) | (c & ~v[3])
          if (!no && !yes) return
          if (no && yes) {
            free++
            last = v
          } else if (yes) weight ^= 1
        }
        if (!free && weight) return
        if (free === 1) {
          const k = last[0]
          for (let j = 0; j < 3; j++) {
            const old = d[k + j],
              m = weight ? last[j + 1] : ~last[j + 1]
            if ((old & m) !== old) {
              d[k + j] = old & m
              edit = true
            }
          }
        }
      }
      if (!edit) break
    }
    let mask = 0,
      min = K + 1,
      best = -1
    const values = Array(11).fill(-1)
    for (let i = 0; i < 11; i++) {
      const j = 3 * i,
        N = pc(d[j]) + pc(d[j + 1]) + pc(d[j + 2])
      if (!N) return
      if (N === 1) {
        mask |= 1 << i
        for (let w = 0; w < 3; w++) if (d[j + w]) values[i] = w * 32 + 31 - Math.clz32(d[j + w])
      } else if (N < min) {
        best = i
        min = N
      }
    }
    let changed = false
    for (let j = 0; j < 11; j++) {
      if ((checked >> j) & 1) continue
      if (direct) {
        const rows = rawMatrices[j]
        if (rows.some(row => values[row.b] < 0)) continue
        const span = [0]
        for (const row of rows) {
          const mask = row.words[values[row.b]], length = span.length
          for (let i = 0; i < length; i++) {
            const word = span[i] ^ mask
            if (word && !(word & (word - 1))) return
            span.push(word)
          }
        }
        checked |= 1 << j
        continue
      }
      let selected = 0,
        state = 0
      for (const t of I[j])
        if (values[t.b] >= 0) {
          selected |= 1 << t.pos
          state |= t.code[values[t.b]]
        }
      if (selected === 63) {
        if (!S.has(state)) return
        checked |= 1 << j
        continue
      }
      const tab = U[selected]
      if (!tab) continue
      let h = 0
      for (const pos of tab.p) h = 16 * h + ((state >> (4 * pos)) & 15)
      const nq = tab.q.length
      for (let k = 0; k < nq; k++) {
        const bits = tab.table[h * nq + k]
        if (!bits) return
        if (bits === 65535) continue
        const t = I[j][tab.q[k]],
          idx = 3 * t.b
        let b = t.cache.get(bits)
        if (!b) {
          b = [0, 0, 0]
          for (let mm = bits; mm; mm &= mm - 1) {
            const a = t.base[31 - Math.clz32(mm & -mm)]
            b[0] |= a[0]
            b[1] |= a[1]
            b[2] |= a[2]
          }
          t.cache.set(bits, b)
        }
        let any = 0
        for (let z = 0; z < 3; z++) {
          const v = d[idx + z] & b[z]
          any |= v
          if (v !== d[idx + z]) {
            d[idx + z] = v
            changed = true
          }
        }
        if (!any) return
      }
    }
    if (changed) {
      solve(d, checked)
      return
    }
    if (best < 0) {
      complete++
      hit.push(values)
      return
    }
    for (let w = 0; w < 3; w++) {
      let m = d[3 * best + w]
      while (m) {
        const bit = m & -m
        m ^= bit
        const n = d.slice()
        n.fill(0, 3 * best, 3 * best + 3)
        n[3 * best + w] = bit
        solve(n, checked)
        if (stop) return
      }
    }
  }
  solve(d, 0)
  return { nodes, complete, stop, hit }
}
// Two disjoint bitsets store the coefficients one and two of a row over the ternary field.
function ternaryDifferenceObstruction(model) {
  const { rows, O } = model,
    k = O.length,
    b = rows.length,
    g = Array.from({ length: k + b }, (_, i) => i),
    find = (i) => (g[i] === i ? i : (g[i] = find(g[i])))
  let n = 0
  const V = rows.map((r, h) => {
    const v = {}
    for (const i of r) {
      const x = find(h),
        y = find(b + i)
      if (x === y) v[i] = n++
      else {
        g[x] = y
        v[i] = -1
      }
    }
    return v
  })
  const L = Math.ceil(n / 32),
    p = Array(n).fill(null),
    F = []
  let rank = 0
  const cell = () => new Int32Array(2 * L),
    add = (v, i, sign) => {
      if (i < 0) return
      const j = i >>> 5,
        mask = 1 << i % 32
      if (v[j] & mask || v[L + j] & mask) throw Error('repeated equation entry')
      v[(sign === 1 ? 0 : L) + j] |= mask
    }
  function reduce(v, save) {
    for (let j = L - 1; j >= 0; j--) {
      let m = v[j] | v[L + j]
      while (m) {
        const t = 31 - Math.clz32(m),
          h = j * 32 + t,
          mask = 1 << t,
          neg = (v[j] & mask) !== 0,
          eq = p[h]
        if (!eq) {
          if (save) {
            if (!neg) {
              for (let k = 0; k <= j; k++) {
                const tmp = v[k]
                v[k] = v[L + k]
                v[L + k] = tmp
              }
            }
            p[h] = v
            rank++
            return true
          }
          m &= ~mask
          continue
        }
        for (let k = 0; k <= j; k++) {
          const x = v[k],
            y = v[L + k],
            a = eq[(neg ? L : 0) + k],
            b = eq[(neg ? 0 : L) + k],
            c = ~(x | y),
            d = ~(a | b)
          v[k] = (c & a) | (x & d) | (y & b)
          v[L + k] = (c & b) | (y & d) | (x & a)
        }
        m = (v[j] | v[L + j]) & (mask - 1)
      }
    }
    return false
  }
  for (let i = 0; i < k; i++)
    for (let j = i + 1; j < k; j++) {
      const c = O[i][j]
      if (!c.length) continue
      const a = cell(),
        f = cell()
      for (let l = 0; l < c.length; l++) {
        const h = c[l]
        add(a, V[h][i], 1)
        add(a, V[h][j], 2)
        if (l < 2) {
          add(f, V[h][i], l ? 2 : 1)
          add(f, V[h][j], l ? 1 : 2)
        }
      }
      reduce(a, true)
      F.push(f)
    }
  if (rank === n) return { d: 0, possible: false }
  for (const f of F) {
    reduce(f, false)
    if (f.every((x) => !x)) return { d: n - rank, possible: false }
  }
  return { d: n - rank, possible: true }
}
const direct = process.argv.includes('--direct')
const P = problem(),
  aut = biplaneAut(P),
  G = paletteActions(P, aut),
  { codes, sites } = direct ? { codes: [], sites: [] } : admissibleLocalMatrices(P, aut),
  I = transportLocalMatrices(sites),
  allowed = new Set(codes),
  U = direct ? [] : partialMatrixTables(codes),
  roots = []
const stab = G.filter((h) => h[0].b === 0),
  orbitSeen = new Set(),
  representatives = []
for (let x = 0; x < 85; x++)
  if (!orbitSeen.has(x)) {
    representatives.push(x)
    for (const h of stab) orbitSeen.add(h[0].t[x])
  }
assert.deepEqual(representatives, [0, 1, 5, 14, 19])
const classes = new Map()
for (const v of representatives) {
  const z = countPhysicalPalettes(P, G, [[0, v]], 50000000, I, allowed, U, direct)
  assert(!z.stop)
  roots.push({ v, nodes: z.nodes, passing: z.complete })
  for (const t of z.hit) {
    let key = null,
      winner
    for (const h of G) {
      const w = Array(11)
      for (let j = 0; j < 11; j++) w[h[j].b] = h[j].t[t[j]]
      const k = w.map((i) => String.fromCharCode(65 + i)).join('')
      if (key === null || k < key) {
        key = k
        winner = w
      }
    }
    classes.set(key, winner)
  }
}
assert.deepEqual(
  roots.map((q) => q.passing),
  [144, 54, 0, 0, 0],
)
assert.equal(classes.size, 21)
const identity = Array.from({ length: 11 }, (_, j) => j),
  tested = []
for (const X of [...classes]
  .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
  .map((t) => t[1])) {
  const S = equivSigns(P, X, identity)
  if (!S) {
    tested.push({ palette: X, signs: 0 })
    continue
  }
  const dimensions = {}
  let successes = 0
  for (const sign of S.signs) {
    const m = fromSign(P, X, sign),
      r = ternaryDifferenceObstruction(m)
    dimensions[r.d] = (dimensions[r.d] || 0) + 1
    if (r.possible) successes++
    if (process.argv.includes('--independent')) {
      const q = ternary(m)
      assert.equal(q.d, r.d)
      assert.equal(!q.zero, r.possible)
    }
  }
  assert.equal(successes, 0)
  tested.push({ palette: X, signs: S.signs.length, dimensions, successes })
}
assert.equal(
  tested.reduce((n, c) => n + c.signs, 0),
  5632,
)
console.log(JSON.stringify({ unlabelled: classes.size, roots, tested }, null, 2))

