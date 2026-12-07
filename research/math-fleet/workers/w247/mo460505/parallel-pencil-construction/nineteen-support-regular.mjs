import assert from 'node:assert/strict'
import { enumerateSignedColumns } from './seventeen-support-global-interchange.mjs'
function regularBases(R) {
  const pc = (x) => {
    let n = 0
    while (x) {
      x &= x - 1
      n++
    }
    return n
  }
  const C = Array.from({ length: 2048 }, (_, i) => i).filter(
      (x) => pc(x) === 6 && R.every((r) => pc(r & x) === 3),
    ),
    d = 22 - 2 * R.length
  if (C.length < d) return { C, nodes: 1, answers: [] }
  const E = [{ need: d, ids: C.map((_, i) => i) }]
  for (let i = 0; i < 11; i++)
    for (let j = 0; j <= i; j++) {
      const f = (b) => (b >> i) & 1 && (b >> j) & 1
      E.push({
        need: (i === j ? 12 : 6) - 2 * R.filter(f).length,
        ids: C.flatMap((m, k) => (f(m) ? [k] : [])),
      })
    }
  const answers = []
  let nodes = 0
  function visit(values) {
    nodes++
    let better = true,
      pivot = -1
    while (better) {
      better = false
      let best = 1e20
      pivot = -1
      for (const e of E) {
        const F = e.ids.filter((i) => values[i] === -1),
          a = e.need - e.ids.filter((i) => values[i] === 1).length
        if (a < 0 || a > F.length) return
        if (!F.length) continue
        if (a === 0 || a === F.length) {
          for (const h of F) values[h] = a ? 1 : 0
          better = true
          continue
        }
        const score = F.length + Math.min(a, F.length - a) / 10
        if (score < best) {
          best = score
          pivot = F[0]
        }
      }
    }
    if (pivot < 0) {
      if (values.some((q) => q < 0)) throw Error('unfinished')
      answers.push(C.filter((_, i) => values[i] === 1))
      return
    }
    for (const q of [0, 1]) {
      const a = values.slice()
      a[pivot] = q
      visit(a)
    }
  }
  visit(C.map(() => -1))
  return { C, nodes, answers }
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
function classifyBase(row) {
  const { R, C, answers } = row,
    G = groupOfNormal(R),
    seen = new Set(),
    models = []
  if (!answers.length) return { order: G.length, models }
  const tr = (b, p) => p.reduce((s, v, i) => s + (((b >> i) & 1) << v), 0)
  for (const S of answers) {
    const key = S.join(',')
    if (seen.has(key)) continue
    let stab = 0
    for (const p of G) {
      const k = S.map((m) => tr(m, p))
        .sort((a, b) => a - b)
        .join(',')
      if (k === key) stab++
      seen.add(k)
    }
    const orth = (a, b) => {
        let x = a & b,
          k = 0
        while (x) {
          x &= x - 1
          k++
        }
        return k === 3
      },
      AA = []
    function choose(li, chosen) {
      if (chosen.length === 8) {
        const rest = S.filter((x) => !chosen.includes(x))
        if (rest.every((x, i) => rest.slice(0, i).every((y) => orth(x, y))))
          AA.push(chosen.slice())
        return
      }
      if (li.length + chosen.length < 8) return
      for (let j = 0; j < li.length; j++)
        choose(
          li.slice(j + 1).filter((x) => orth(x, li[j])),
          [...chosen, li[j]],
        )
    }
    choose(S, [])
    models.push({
      S,
      stabilizer: stab,
      decompositions: AA.length / 2,
      left: AA[0] || null,
    })
  }
  return { order: G.length, models }
}
const triples = [
  [63, 455, 504],
  [63, 455, 729],
  [63, 455, 1611],
]
const initial = [],
  cases = [],
  order = Array.from({ length: 11 }, (_, i) => i)
const selected = process.argv[2] === undefined ? null : Number(process.argv[2])
let index = 0
for (const R of triples) {
  const z = regularBases(R),
    q = classifyBase({ R, ...z })
  initial.push({
    common: R,
    candidates: z.C.length,
    searchNodes: z.nodes,
    balancedChoices: z.answers.length,
    groupOrder: q.order,
    orbits: q.models.length,
  })
  for (const b of q.models) {
    const id = index++
    if (selected !== null && selected !== id) continue
    const scan = enumerateSignedColumns([...R, ...R, ...b.S], order, 10000000)
    assert(!scan.stop)
    assert.equal(scan.solutions, 0)
    cases.push({
      common: R,
      singles: b.S,
      supportAutomorphisms: b.stabilizer,
      biplaneDecompositions: b.decompositions,
      scan,
    })
  }
}
assert.deepEqual(
  initial.map((q) => [q.candidates, q.balancedChoices, q.orbits]),
  [
    [0, 0, 0],
    [32, 76, 6],
    [32, 76, 5],
  ],
)
assert.equal(index, 11)
console.log(JSON.stringify({ initial, cases }, null, 2))
