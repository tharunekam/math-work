import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
function signedBiplanes(
  common,
  left,
  right,
  order,
  cap = 1000000,
  visit = () => {},
) {
  const base = [...common, ...common, ...left, ...right],
    masks = Array.from({ length: 11 }, (_, v) =>
      base.reduce((m, b, h) => m + (((b >> v) & 1) << h), 0),
    ),
    pc = (x) => {
      x -= (x >>> 1) & 0x55555555
      x = (x & 0x33333333) + ((x >>> 2) & 0x33333333)
      return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
    }
  const X = Array(11).fill(0),
    opts = [],
    rowsAt = [],
    overlaps = [],
    depth = Array(12).fill(0)
  let covered = 0
  for (let h = 0; h < 11; h++) {
    const v = order[h],
      see = masks[v] & covered,
      free = see & (see - 1),
      sub = []
    let a = free
    for (;;) {
      sub.push(a)
      if (a === 0) break
      a = (a - 1) & free
    }
    opts.push(sub)
    covered |= masks[v]
    rowsAt.push(
      Array.from({ length: 22 }, (_, i) => i).filter((i) => (base[i] >> v) & 1),
    )
  }
  for (let a = 0; a < 22; a++)
    for (let b = 0; b < a; b++) {
      const size = pc(base[a] & base[b])
      if (size > 3) overlaps.push({ a, b, size })
    }
  const valid = opts.map((S, h) =>
    order.slice(0, h).map((j) => {
      const raw = masks[j] & masks[order[h]],
        map = new Map(),
        len = Math.ceil(S.length / 32)
      let pat = raw
      for (;;) {
        const bits = new Uint32Array(len)
        for (let k = 0; k < S.length; k++)
          if (pc((S[k] ^ pat) & raw) === 3) bits[k >> 5] |= 1 << (k & 31)
        map.set(pat, bits)
        if (!pat) break
        pat = (pat - 1) & raw
      }
      return { raw, map }
    }),
  )
  const agreement = new Uint8Array(overlaps.length),
    seen = new Uint8Array(overlaps.length)
  const updated = order.map((v) =>
    overlaps
      .map(({ a, b }, i) => (((base[a] & base[b]) >> v) & 1 ? i : -1))
      .filter((i) => i >= 0),
  )
  let nodes = 0,
    solutions = 0,
    stop = false
  function dfs(h) {
    if (++nodes > cap) {
      stop = true
      return
    }
    depth[h]++
    if (h === 11) {
      solutions++
      const rows = base.flatMap((b, j) =>
        [0, 1].map((e) =>
          Array.from({ length: 11 }, (_, i) => i)
            .filter((i) => (b >> i) & 1)
            .map((i) => 2 * i + (((X[i] >> j) & 1) ^ e)),
        ),
      )
      visit(rows)
      return
    }
    const v = order[h],
      updates = updated[h]
    for (const u of updates) seen[u]++
    const D = valid[h].map(({ raw, map }, j) => map.get(X[order[j]] & raw)),
      found = []
    for (let k = 0; k < Math.ceil(opts[h].length / 32); k++) {
      let w = ~0
      for (const p of D) w &= p[k]
      while (w) {
        const bit = w & -w,
          idx = k * 32 + 31 - Math.clz32(bit)
        if (idx < opts[h].length) found.push(opts[h][idx])
        w &= w - 1
      }
    }
    for (const s of found) {
      if (stop) break
      let fit = true
      for (const u of updates) {
        const { a, b, size } = overlaps[u],
          e = agreement[u] + (1 ^ (((s >> a) ^ (s >> b)) & 1))
        if (e > 3 || seen[u] - e > 3) {
          fit = false
          break
        }
      }
      if (!fit) continue
      for (const u of updates) {
        const { a, b } = overlaps[u]
        agreement[u] += 1 ^ (((s >> a) ^ (s >> b)) & 1)
      }
      X[v] = s
      dfs(h + 1)
      for (const u of updates) {
        const { a, b } = overlaps[u]
        agreement[u] -= 1 ^ (((s >> a) ^ (s >> b)) & 1)
      }
    }
    for (const u of updates) seen[u]--
  }
  dfs(0)
  return { nodes, depth, solutions, stop }
}
const T = JSON.parse(
  readFileSync(
    new URL('./seventeen-support-classification.json', import.meta.url),
  ),
).models
const order = Array.from({ length: 11 }, (_, i) => i)
const output = T.map((o) => {
  const result = signedBiplanes(o.common, o.left, o.right, order, 5000000)
  assert.equal(result.stop, false)
  assert.equal(result.solutions, 0)
  return { automorphisms: o.supportAutomorphisms, order, ...result }
})
assert.deepEqual(
  output.map((r) => r.nodes),
  [1982276, 2248868],
)
console.log(JSON.stringify(output, null, 2))
