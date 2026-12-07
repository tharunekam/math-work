import { readFileSync } from 'node:fs'
import { pathToFileURL } from 'node:url'
import { markedChoices, lift } from './model.mjs'

function parseKaski(s) {
  const designs = new Map(),
    generators = new Map()
  for (const m of s.matchAll(/B\[(\d+)\]\s*:=\s*(\[\[[^\n;]*?\]\]);/g))
    designs.set(
      +m[1],
      JSON.parse(m[2]).map((r) => r.map((x) => x - 1)),
    )
  for (const m of s.matchAll(/G\[(\d+)\]\s*:=\s*Group\(\[([^\n;]+)\]\);/g)) {
    const g = []
    for (const v of m[2].matchAll(/(?:\([\d,\s]+\))+/g)) {
      const p = Array.from({ length: 13 }, (_, i) => i)
      for (const cycle of v[0].matchAll(/\(([\d,\s]+)\)/g)) {
        const a = cycle[1].split(',').map((n) => Number(n) - 1)
        a.forEach((x, i) => (p[x] = a[(i + 1) % a.length]))
      }
      g.push(p)
    }
    generators.set(+m[1], g)
  }
  return [...designs]
    .filter(([i]) => generators.has(i))
    .map(([id, B]) => ({ id, B, G: generators.get(id) }))
}

function subgroups(gens, order) {
  const I = Array.from({ length: 13 }, (_, i) => i),
    compose = (p, q) => q.map((i) => p[i])
  const key = (p) => String.fromCharCode(...p),
    inverse = (p) => p.map((_, i) => p.indexOf(i))
  const group = [I],
    seen = new Set([key(I)])
  for (let j = 0; j < group.length; j++)
    for (const p of gens) {
      const q = compose(group[j], p)
      if (!seen.has(key(q))) {
        seen.add(key(q))
        group.push(q)
      }
    }
  const used = new Set(),
    reps = []
  for (const p of group.slice(1)) {
    if (used.has(key(p))) continue
    const powers = []
    let u = p
    while (key(u) !== key(I)) {
      powers.push(u)
      u = compose(u, p)
    }
    if (powers.length !== order - 1) continue
    for (const g of group)
      for (const v of powers) used.add(key(compose(g, compose(v, inverse(g)))))
    reps.push(p)
  }
  return { groupOrder: group.length, reps }
}

function cyclotomicSieve(permutation) {
  const p = permutation,
    N = 26,
    pointPairs = new Map(),
    minimum = new Map()
  const pair = (x, y) => Math.max(x, y) * 13 + Math.min(x, y)
  for (let a = 0; a < 13; a++)
    for (let b = 0; b < a; b++) {
      const c = pair(a, b)
      if (pointPairs.has(c)) continue
      const j = minimum.size
      let x = a,
        y = b,
        length = 0
      do {
        pointPairs.set(pair(x, y), j)
        x = p[x]
        y = p[y]
        length++
      } while (pair(x, y) !== c)
      if (length !== 3) return null
      minimum.set(c, j)
    }
  if (minimum.size !== N) return null
  const add = [],
    mul = [],
    inv = []
  for (let u = 0; u < 25; u++) {
    add[u] = []
    mul[u] = []
    for (let v = 0; v < 25; v++) {
      const a = u % 5,
        b = Math.floor(u / 5),
        c = v % 5,
        d = Math.floor(v / 5)
      add[u][v] = ((a + c) % 5) + 5 * ((b + d) % 5)
      mul[u][v] =
        ((a * c - b * d + 25) % 5) + 5 * ((a * d + b * c - b * d + 25) % 5)
    }
    if (u) inv[u] = mul[u].indexOf(1)
  }
  function surviving(A) {
    let h = 0
    const col = []
    for (let j = 0; j < N; j++) {
      let i = h
      while (i < N && !A[i][j]) i++
      if (i === N) continue
      ;[A[h], A[i]] = [A[i], A[h]]
      const s = inv[A[h][j]]
      for (let k = j + 1; k < N; k++) A[h][k] = mul[s][A[h][k]]
      A[h][j] = 1
      for (i = h + 1; i < N; i++)
        if (A[i][j]) {
          const scale = mul[4][A[i][j]]
          for (let k = j + 1; k < N; k++)
            A[i][k] = add[A[i][k]][mul[scale][A[h][k]]]
          A[i][j] = 0
        }
      col.push(j)
      h++
    }
    const d = N - h
    if (!d) return { d, live: 0 }
    const pivot = new Map(col.map((j, i) => [j, i])),
      B = Array(N)
    let next = 0,
      live = 0
    for (let j = N - 1; j >= 0; j--) {
      const v = new Uint8Array(d)
      if (!pivot.has(j)) v[next++] = 1
      else {
        const a = A[pivot.get(j)]
        for (let i = j + 1; i < N; i++)
          if (a[i])
            for (let k = 0; k < d; k++) v[k] = add[v[k]][mul[a[i]][B[i][k]]]
        for (let k = 0; k < d; k++) v[k] = mul[4][v[k]]
      }
      B[j] = v
      if (v.some((x) => x)) live |= 1 << j
    }
    return { d, live }
  }
  const mask = (r) => r.reduce((s, i) => s | (1 << i), 0)
  return function screen(rows) {
    const lookup = new Map(rows.map(({ H }, h) => [mask(H), h]))
    const action = []
    for (const { H, T } of rows) {
      const h = lookup.get(mask(H.map((i) => p[i])))
      for (const x of T) action.push(3 * h + rows[h].T.indexOf(p[x]))
    }
    const varId = new Int8Array(78).fill(-1),
      power = new Int8Array(78)
    let n = 0
    for (let j = 0; j < 78; j++)
      if (varId[j] < 0) {
        let x = j,
          a = 0
        do {
          varId[x] = n
          power[x] = a++
          x = action[x]
        } while (x !== j)
        if (a !== 3) throw Error('unexpected coordinate stabilizer')
        n++
      }
    if (n !== N) throw Error('unexpected orbit count')
    const A = Array.from({ length: N }, () => new Uint8Array(N))
    const C = Array.from({ length: N }, () => new Uint8Array(N)),
      w = [1, 5, 24]
    for (const [h, { H, T }] of rows.entries())
      for (let a = 0; a < 3; a++) {
        const x = T[a],
          v = 3 * h + a,
          j = varId[v]
        for (const y of [...H, ...T])
          if (y !== x) {
            const i = minimum.get(pair(x, y))
            if (i === undefined) continue
            const s = x > y ? 1 : 4
            A[i][j] = add[A[i][j]][s]
            C[i][j] = add[C[i][j]][mul[s][w[power[v]]]]
          }
      }
    const invariant = surviving(A),
      nontrivial = surviving(C)
    return {
      d: invariant.d + 2 * nontrivial.d,
      possible: (invariant.live | nontrivial.live) === (1 << N) - 1,
    }
  }
}

function scanCatalogue(caseData, prime, plain = false) {
  const { id, B, G } = caseData,
    group = subgroups(G, prime)
  const representatives = []
  for (const permutation of group.reps) {
    const screen = prime === 3 && !plain ? cyclotomicSieve(permutation) : null
    const kernelDimensions = {},
      solutions = []
    let refined = 0
    const markings = markedChoices(B, permutation, (rows) => {
      const early = screen ? screen(rows) : null
      let result = null
      if (!early || early.possible) {
        refined++
        result = lift(rows)
        if (early && early.d !== result.d)
          throw Error('inconsistent dimensions')
        if (result.table) solutions.push({ rows, table: result.table })
      }
      const d = early ? early.d : result.d
      kernelDimensions[d] = (kernelDimensions[d] || 0) + 1
    })
    representatives.push({
      permutation,
      markings,
      kernelDimensions,
      refined,
      solutions,
    })
  }
  return { id, groupOrder: group.groupOrder, representatives }
}

export { parseKaski, subgroups }

if (
  process.argv[1] &&
  import.meta.url === pathToFileURL(process.argv[1]).href
) {
  const [path, primeRaw, startRaw, endRaw, mode] = process.argv.slice(2)
  if (!path)
    throw Error(
      'pass one Kaski d1365aoN.txt data file, prime, first index and final index',
    )
  const prime = Number(primeRaw || 3),
    start = Number(startRaw || 1),
    end = Number(endRaw || Infinity)
  const records = parseKaski(readFileSync(path, 'utf8')).filter(
    (d) => d.id >= start && d.id <= end,
  )
  for (const d of records)
    console.log(JSON.stringify(scanCatalogue(d, prime, mode === 'plain')))
}
