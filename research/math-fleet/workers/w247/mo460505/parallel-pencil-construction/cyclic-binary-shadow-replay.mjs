// Independent replay. Uses explicit group differences and direct coefficient addition in F3.
// No row-reduction or packed frequency vectors are needed here.
import { readFileSync } from 'node:fs'
function alternateCensus() {
  const significant = (x) => {
    let s = 0
    while (x) {
      x &= x - 1
      s++
    }
    return s
  }
  const shift = (row, k) =>
    row.map((v) => 2 * ((Math.floor(v / 2) + k) % 11) + (v % 2))
  const mask = (row) => row.reduce((s, v) => s + 2 ** v, 0)
  function bin(a, b) {
    const i = Math.floor(a / 2),
      j = Math.floor(b / 2)
    if (i === j) throw Error('repeated group')
    const d = (j - i + 11) % 11
    if (a % 2 === b % 2) return (a % 2) * 5 + Math.min(d, 11 - d) - 1
    return 10 + (a % 2 === 0 ? d : 11 - d) - 1
  }
  const candidates = []
  function submit(row) {
    const orbit = Array.from({ length: 11 }, (_, t) => mask(shift(row, t)))
    if (
      orbit[0] !== Math.min(...orbit) ||
      orbit.slice(1).some((r) => significant(r & orbit[0]) >= 4)
    )
      return
    const freq = Array(20).fill(0)
    for (let i = 0; i < 6; i++)
      for (let j = 0; j < i; j++) freq[bin(row[i], row[j])]++
    if (freq.some((n) => n > 3)) return
    candidates.push({ orbit, freq })
  }
  function grow(g, row) {
    if (row.length === 6) return submit(row)
    if (row.length + 11 - g < 6) return
    grow(g + 1, row)
    grow(g + 1, [...row, 2 * g])
    grow(g + 1, [...row, 2 * g + 1])
  }
  grow(0, [])
  const C = candidates.sort((a, b) => a.orbit[0] - b.orbit[0]),
    limit = C.length
  const compatible = (x, y) =>
    C[y].orbit.every((m) => significant(C[x].orbit[0] & m) < 4)
  const spectrum = new Map()
  let pairCount = 0
  for (let j = 1; j < limit; j++)
    for (let i = 0; i < j; i++) {
      const digits = []
      let t = 0
      for (; t < 20; t++) {
        const v = C[i].freq[t] + C[j].freq[t]
        if (v > 3) break
        digits.push(v)
      }
      if (t !== 20 || !compatible(i, j)) continue
      const key = digits.join(''),
        code = i * limit + j
      if (!spectrum.has(key)) spectrum.set(key, [])
      spectrum.get(key).push(code)
      pairCount++
    }
  const answers = []
  for (const [key, A] of spectrum) {
    const opp = Array.from(key, (x) => 3 - Number(x)).join('')
    if (!spectrum.has(opp)) continue
    for (const x of A)
      for (const y of spectrum.get(opp)) {
        const i = Math.floor(x / limit),
          j = x % limit,
          k = Math.floor(y / limit),
          l = y % limit
        if (
          j >= k ||
          ![i, j].every((a) => [k, l].every((b) => compatible(a, b)))
        )
          continue
        const raw = [i, j, k, l].flatMap((h) => C[h].orbit)
        const tally = new Uint8Array(484)
        for (const m of raw) {
          const row = Array.from({ length: 22 }, (_, v) => v).filter(
            (v) => (m >> v) & 1,
          )
          for (const a of row) for (const b of row) tally[22 * a + b]++
        }
        for (let a = 0; a < 22; a++)
          for (let b = 0; b < 22; b++)
            if (
              tally[22 * a + b] !== (a === b ? 12 : a >> 1 === b >> 1 ? 0 : 3)
            )
              throw Error('developed spectrum')
        answers.push([i, j, k, l].map((h) => C[h].orbit[0]).join(','))
      }
  }
  return { count: limit, pairCount, keys: answers.sort() }
}
function normalKeys(B) {
  const result = []
  for (let m = 1; m < 11; m++)
    for (let f = 0; f < 2; f++) {
      const C = B.map((mask) => {
        let z = 0
        for (let i = 0; i < 22; i++)
          if ((mask >> i) & 1)
            z |= 1 << (2 * ((m * (i >> 1)) % 11) + ((i & 1) ^ f))
        let least = z
        for (let t = 1; t < 11; t++) {
          z = ((z << 2) & 0x3fffff) | (z >> 20)
          least = Math.min(least, z)
        }
        return least
      }).sort((a, b) => a - b)
      result.push(C.join(','))
    }
  return result
}
function unroll(B) {
  const out = []
  for (const b of B) {
    let w = b
    for (let k = 0; k < 11; k++) {
      out.push(
        Array.from({ length: 22 }, (_, v) => v).filter((v) => (w >> v) & 1),
      )
      w = ((w << 2) & 0x3fffff) | (w >> 20)
    }
  }
  return out
}
const raw = JSON.parse(
  readFileSync(
    new URL('./cyclic-binary-shadow-receipt.json', import.meta.url),
    'utf8',
  ),
)
const census = alternateCensus(),
  orbits = new Map()
for (const key of census.keys) {
  const normalized = normalKeys(key.split(',').map(Number)).sort()[0]
  orbits.set(normalized, 1 + (orbits.get(normalized) || 0))
}
if (
  census.count !== raw.candidates ||
  census.pairCount !== raw.compatiblePairs ||
  census.keys.length !== raw.balancedShadows ||
  orbits.size !== raw.classes.length
)
  throw Error('census count')
for (const item of raw.classes) {
  const base = item.baseMasks.join(',')
  if (orbits.get(base) !== item.normalizerOrbit)
    throw Error('missing or repeated class')
  orbits.delete(base)
  const rows = unroll(item.baseMasks),
    pairs = []
  for (let a = 0; a < 22; a++)
    for (let b = a + 1; b < 22; b++)
      if (a >> 1 !== b >> 1) {
        const occ = rows.flatMap((r, h) =>
          r.includes(a) && r.includes(b) ? [h] : [],
        )
        if (occ.length !== 3) throw Error('three occurrences required')
        pairs.push({ a, b, occ })
      }
  const coeff = Array(264).fill(0)
  function accumulate(pair, weights) {
    for (let t = 0; t < 3; t++) {
      const h = pair.occ[t]
      coeff[6 * h + rows[h].indexOf(pair.a)] += weights[t]
      coeff[6 * h + rows[h].indexOf(pair.b)] -= weights[t]
    }
  }
  for (const code of item.combination) {
    const c = Math.sign(code)
    accumulate(pairs[Math.abs(code) - 1], [c, c, c])
  }
  accumulate(pairs[item.pair], [-1, 1, 0])
  if (coeff.some((x) => x % 3 !== 0)) throw Error('false certificate: ' + base)
}
if (orbits.size) throw Error('unverified classes')
console.log(
  JSON.stringify({
    candidates: census.count,
    compatiblePairs: census.pairCount,
    balancedShadows: census.keys.length,
    classesChecked: raw.classes.length,
    fullCoefficientIdentities: raw.classes.length,
  }),
)
