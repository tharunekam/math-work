import assert from 'node:assert/strict'
function exceptionalRows(normals, ones, twos, cap = 10000000) {
  const tag = [
      ...Array(normals).fill(4),
      ...Array(ones).fill(1),
      ...Array(twos).fill(2),
    ],
    n = tag.length,
    all = 2 ** n
  const r = new Uint8Array(all),
    candidates = []
  for (let s = 1; s < all; s++) {
    const v = s & -s
    r[s] = (r[s - v] + tag[31 - Math.clz32(v)]) % 3
    if (!r[s]) candidates.push(s)
  }
  const counts = Array(n).fill(0),
    col = [],
    solutions = [],
    history = Array(n).fill(0),
    cross = []
  for (let i = 0; i < normals; i++)
    for (let j = i + 1; j < n; j++) cross.push({ i, j, h: 0 })
  let visits = 0,
    limit = false
  function search(C, used) {
    if (++visits > cap) {
      limit = true
      return
    }
    if (counts.every((v) => v === 6)) {
      if (cross.every((x) => x.h === 3) && new Set(history).size === n)
        solutions.push(col.map((q) => q.slice()))
      return
    }
    let union = 0
    for (const s of C) union |= s
    if (
      counts.some((v, i) => v < 6 && (!((union >> i) & 1) || 6 - v > 11 - used))
    )
      return
    const pre = Array(n).fill(0)
    for (let i = 0; i < n; i++)
      for (let j = 0; j < i; j++)
        if (tag[i] === tag[j] && history[i] === history[j]) pre[i] |= 1 << j
    for (let k = 0; k < C.length; k++) {
      const s = C[k]
      if (pre.some((a, i) => (s >> i) & 1 && a & ~s)) continue
      const hit = counts.flatMap((v, i) => ((s >> i) & 1 ? [i] : [])),
        touched = cross.filter((a) => (s >> a.i) & 1 && (s >> a.j) & 1)
      const high = Math.min(
        11 - used,
        ...hit.map((i) => 6 - counts[i]),
        ...touched.map((a) => 3 - a.h),
      )
      if (high <= 0) continue
      const D = C.slice(k + 1).filter((v) => r[s & v] === 0)
      const bit = 1 << col.length
      for (const i of hit) history[i] += bit
      for (let m = 1; m <= high; m++) {
        for (const i of hit) counts[i]++
        for (const a of touched) a.h++
        col.push([s, m])
        search(D, used + m)
        col.pop()
        if (limit) return
      }
      for (const i of hit) {
        history[i] -= bit
        counts[i] -= high
      }
      for (const a of touched) a.h -= high
    }
  }
  search(candidates, 0)
  return { normals, ones, twos, visits, limit, solutions }
}

function hadamardPartials(maxU = 9) {
  const pc = (x) => {
    let n = 0
    while (x) {
      x &= x - 1
      n++
    }
    return n
  }
  const all = Array.from({ length: 2048 }, (_, i) => i).filter(
    (x) => pc(x) === 6,
  )
  function perms(n) {
    const A = []
    function rec(p, left) {
      if (!left.length) A.push(p)
      else
        for (const v of left)
          rec(
            [...p, v],
            left.filter((x) => x !== v),
          )
    }
    rec(
      [],
      Array.from({ length: n }, (_, i) => i),
    )
    return A
  }
  let layers = [[[]]]
  for (let u = 1; u <= maxU; u++) {
    const accepted = [],
      seen = new Set(),
      per = u <= 6 ? perms(u) : null
    function canon(rows) {
      const words = Array.from({ length: 11 }, (_, i) =>
        rows.reduce((s, b, j) => s + (((b >> i) & 1) << j), 0),
      )
      if (!per) return rows.join(',')
      let key = null
      for (const p of per) {
        const w = words
          .map((r) => p.reduce((s, j, i) => s + (((r >> j) & 1) << i), 0))
          .sort((a, b) => a - b)
        const k = String.fromCharCode(...w)
        if (key === null || k < key) key = k
      }
      return key
    }
    for (const R of layers[u - 1]) {
      const col = Array.from({ length: 11 }, (_, i) =>
        R.reduce((s, b, j) => s + (((b >> i) & 1) << j), 0),
      )
      const masks = col.map((v, i) =>
        col.reduce((s, w, j) => s + (j < i && v === w ? 1 << j : 0), 0),
      )
      for (const row of all) {
        if (
          R.some((a) => pc(a & row) !== 3) ||
          masks.some((v, i) => (row >> i) & 1 && v & ~row)
        )
          continue
        const T = [...R, row].sort((a, b) => a - b),
          key = canon(T)
        if (seen.has(key)) continue
        seen.add(key)
        accepted.push(T)
      }
    }
    layers.push(accepted)
  }
  return layers
}

function weightVectors(R) {
  const pc = (x) => {
    let n = 0
    while (x) {
      x &= x - 1
      n++
    }
    return n
  }
  const C = Array.from({ length: 2048 }, (_, x) => x).filter(
    (x) => pc(x) === 6 && R.every((r) => pc(x & r) === 3),
  )
  if (C.length + R.length !== 17) return { C, sol: [] }
  const eq = []
  for (let i = 0; i < 11; i++)
    for (let j = 0; j <= i; j++) {
      const f = (b) => (b >> i) & 1 && (b >> j) & 1
      eq.push({
        need: (i === j ? 24 : 12) - 4 * R.filter(f).length,
        idx: C.flatMap((b, h) => (f(b) ? [h] : [])),
      })
    }
  const sol = [],
    vals = []
  let nodes = 0
  function dfs(d) {
    nodes++
    if (
      eq.some(({ idx, need }) => {
        let left = 0,
          s = 0
        for (const i of idx)
          if (i < d) s += vals[i]
          else left++
        return s + left > need || s + 3 * left < need
      })
    )
      return
    if (d === C.length) {
      sol.push(vals.slice())
      return
    }
    for (let v = 1; v <= 3; v++) {
      vals.push(v)
      dfs(d + 1)
      vals.pop()
    }
  }
  dfs(0)
  return { C, sol, nodes }
}

function normalAut(R, C, sol) {
  const cols = Array.from({ length: 11 }, (_, i) =>
      R.reduce((s, b, j) => s + (((b >> i) & 1) << j), 0),
    ),
    p = [],
    groups = Array.from(new Set(cols)),
    G = []
  const rp = []
  function rec(left) {
    if (!left.length) {
      const dest = cols.map((v) =>
        rp.reduce((s, i, j) => s + (((v >> j) & 1) << i), 0),
      )
      if (dest.some((u) => !groups.includes(u))) return
      function map(i) {
        if (i === 11) {
          G.push(p.slice())
          return
        }
        for (let j = 0; j < 11; j++)
          if (cols[j] === dest[i] && !p.includes(j)) {
            p.push(j)
            map(i + 1)
            p.pop()
          }
      }
      map(0)
      return
    }
    for (const v of left) {
      rp.push(v)
      rec(left.filter((x) => x !== v))
      rp.pop()
    }
  }
  rec(R.map((_, i) => i))
  const part = sol[0],
    one = C.filter((b, i) => part[i] === 1),
    other = C.filter((b, i) => part[i] === 3)
  const tr = (mask, g) => g.reduce((s, v, i) => s + (((mask >> i) & 1) << v), 0)
  const switchers = G.filter((g) => one.every((b) => other.includes(tr(b, g))))
  return { aut: G.length, swap: switchers.length, pi: switchers[0] }
}
const exclusions = []
for (let u = 0; u <= 3; u++) {
  for (let ones = 0; ones <= Math.floor((7 + u) / 2); ones++) {
    const twos = 7 + u - 2 * ones,
      r = exceptionalRows(u, ones, twos)
    assert(!r.limit)
    assert.equal(r.solutions.length, 0)
    exclusions.push({ quartic: u, ones, twos, visits: r.visits })
  }
}
const L = hadamardPartials(6)
assert.deepEqual(
  L.map((x) => x.length),
  [1, 1, 1, 3, 3, 4, 4],
)
const partial = [],
  models = []
for (let u = 4; u <= 6; u++)
  for (const R of L[u]) {
    const z = weightVectors(R)
    partial.push({
      quartic: u,
      common: R,
      available: z.C.length,
      weightSolutions: z.sol.length,
    })
    if (z.sol.length) {
      assert.equal(z.sol.length, 3)
      const left = z.C.filter((b, i) => z.sol[0][i] === 1),
        right = z.C.filter((b, i) => z.sol[0][i] === 3)
      for (const V of [
        [...R, ...left],
        [...R, ...right],
      ])
        for (let i = 0; i < 11; i++)
          for (let j = 0; j <= i; j++) {
            assert.equal(
              V.filter((b) => (b >> i) & 1 && (b >> j) & 1).length,
              i === j ? 6 : 3,
            )
          }
      const G = normalAut(R, z.C, z.sol)
      assert.equal(G.aut, 2 * G.swap)
      models.push({
        common: R,
        left,
        right,
        supportAutomorphisms: G.aut,
        unequalWeightAutomorphisms: G.aut - G.swap,
        exchangingPermutation: G.pi,
      })
    }
  }
assert.deepEqual(
  models.map((x) => x.supportAutomorphisms),
  [120, 24],
)
console.log(
  JSON.stringify(
    {
      modularExclusions: exclusions,
      partialFamilies: L.map((x) => x.length),
      partial,
      models,
    },
    null,
    2,
  ),
)
