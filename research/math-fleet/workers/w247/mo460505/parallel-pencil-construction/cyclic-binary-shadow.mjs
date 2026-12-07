// Exhaustive cyclic binary-shadow search. Run with Node.js >=18.
// A candidate block orbit has six distinct groups in Z/11 and a bit for each occupied group.
// All masks use labels 2 * group + bit. Pair difference equations are checked over F3.

function cyclicBinary() {
  const pc = (x) => {
      x = x - ((x >>> 1) & 0x55555555)
      x = (x & 0x33333333) + ((x >>> 2) & 0x33333333)
      return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24
    },
    V = Array.from({ length: 11 }, (_, i) => i),
    rot = (m) => ((m << 2) & 0x3fffff) | (m >> 20),
    reps = [],
    pairTab = new Int16Array(22 * 22).fill(-1)
  for (let i = 0; i < 22; i++)
    for (let j = 0; j < i; j++)
      if (i >> 1 !== j >> 1 && pairTab[22 * i + j] < 0) {
        const k = reps.length
        reps.push([i, j])
        for (let h = 0; h < 11; h++) {
          const a = (i + 2 * h) % 22,
            b = (j + 2 * h) % 22
          pairTab[22 * a + b] = pairTab[22 * b + a] = k
        }
      }
  if (reps.length !== 20) throw Error('pair orbits')
  const cand = []
  for (let g = 0; g < 2048; g++) {
    if (pc(g) !== 6) continue
    const gp = V.filter((i) => (g >> i) & 1)
    for (let w = 0; w < 64; w++) {
      const row = gp.map((v, i) => 2 * v + ((w >> i) & 1)),
        mask = row.reduce((u, i) => u | (1 << i), 0),
        ms = [mask]
      for (let h = 1; h < 11; h++) ms.push(rot(ms[h - 1]))
      if (ms.some((m, i) => m < mask || (i && pc(mask & m) > 3))) continue
      const freq = new Uint8Array(20)
      for (let i = 0; i < 6; i++)
        for (let j = 0; j < i; j++) freq[pairTab[22 * row[i] + row[j]]]++
      if (freq.some((v) => v > 3)) continue
      let code = 0,
        a = 0,
        b = 0
      for (let j = 0; j < 20; j++) {
        code += freq[j] * 4 ** j
        if (j < 10) a |= freq[j] << (3 * j)
        else b |= freq[j] << (3 * (j - 10))
      }
      cand.push({ mask, ms, code, a, b })
    }
  }
  const overflow = Array.from({ length: 10 }, (_, i) => 4 << (3 * i)).reduce(
      (a, b) => a | b,
      0,
    ),
    M = new Map(),
    N = cand.length,
    full = 4 ** 20 - 1
  let pairs = 0,
    joins = 0
  function okay(a, b) {
    for (const m of b.ms) if (pc(a.mask & m) > 3) return false
    return true
  }
  for (let i = 0; i < N; i++)
    for (let j = 0; j < i; j++) {
      const a = cand[i],
        b = cand[j]
      if (((a.a + b.a) | (a.b + b.b)) & overflow || !okay(a, b)) continue
      const key = a.code + b.code,
        z = j * N + i
      if (M.has(key)) {
        const old = M.get(key)
        if (typeof old === 'number') M.set(key, [old, z])
        else old.push(z)
      } else M.set(key, z)
      pairs++
    }
  const solutions = []
  for (const [key, A0] of M) {
    const B0 = M.get(full - key)
    if (B0 === undefined) continue
    const A = typeof A0 === 'number' ? [A0] : A0,
      B = typeof B0 === 'number' ? [B0] : B0
    for (const a of A)
      for (const b of B) {
        const i = Math.floor(a / N),
          j = a % N,
          k = Math.floor(b / N),
          l = b % N
        if (j >= k) continue
        joins++
        if (
          !okay(cand[i], cand[k]) ||
          !okay(cand[i], cand[l]) ||
          !okay(cand[j], cand[k]) ||
          !okay(cand[j], cand[l])
        )
          continue
        solutions.push([i, j, k, l].map((v) => cand[v].mask))
      }
  }
  return { N, pairs, joins, solutions }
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

function obstruction(B) {
  const rows = unroll(B),
    pairs = [],
    vars = rows.map((row, h) =>
      Object.fromEntries(row.map((v, i) => [v, 6 * h + i])),
    )
  for (let a = 0; a < 22; a++)
    for (let b = a + 1; b < 22; b++)
      if (Math.floor(a / 2) !== Math.floor(b / 2)) {
        const blocks = rows.flatMap((r, h) =>
          r.includes(a) && r.includes(b) ? [h] : [],
        )
        if (blocks.length !== 3) throw Error('projected multiplicity')
        pairs.push({ a, b, blocks })
      }
  const dimension = 264,
    size = dimension + pairs.length,
    pivots = new Array(dimension)
  function sum(row, other, coef) {
    for (let k = 0; k < size; k++) row[k] = (row[k] + coef * other[k]) % 3
  }
  function reduce(row) {
    for (let i = 0; i < dimension; i++)
      if (row[i] && pivots[i]) sum(row, pivots[i], 3 - row[i])
  }
  function equation(pair, coefs) {
    const row = new Uint8Array(size)
    for (let t = 0; t < 3; t++) {
      const v = vars[pair.blocks[t]]
      row[v[pair.a]] = coefs[t]
      row[v[pair.b]] = (3 - coefs[t]) % 3
    }
    return row
  }
  for (const [i, p] of pairs.entries()) {
    const row = equation(p, [1, 1, 1])
    row[dimension + i] = 1
    reduce(row)
    const pivot = row.subarray(0, dimension).findIndex((x) => x !== 0)
    if (pivot < 0) continue
    if (row[pivot] === 2)
      for (let k = 0; k < size; k++) row[k] = (2 * row[k]) % 3
    pivots[pivot] = row
  }
  let forced = 0,
    certificate
  for (const [i, p] of pairs.entries()) {
    const row = equation(p, [1, 2, 0])
    reduce(row)
    if (row.subarray(0, dimension).some((x) => x)) continue
    forced++
    const eqs = Array.from(row.subarray(dimension)).flatMap((w, h) =>
      w ? [[h, 3 - w]] : [],
    )
    if (!certificate || eqs.length < certificate.eqs.length)
      certificate = { pairIndex: i, eqs }
  }
  if (!certificate) throw Error('no linear obstruction')
  const combo = new Uint8Array(size)
  for (const [j, c] of certificate.eqs)
    sum(combo, equation(pairs[j], [1, 1, 1]), c)
  const target = equation(pairs[certificate.pairIndex], [1, 2, 0])
  if (!combo.every((x, i) => x === target[i]))
    throw Error('certificate mismatch')
  return { forced, certificate }
}

const census = cyclicBinary()
const classes = new Map()
for (const B of census.solutions) {
  const key = normalKeys(B).sort()[0]
  classes.set(key, (classes.get(key) || 0) + 1)
}
const results = Array.from(classes, ([key, orbit]) => {
  const B = key.split(',').map(Number)
  const { forced, certificate } = obstruction(B)
  return {
    baseMasks: B,
    normalizerOrbit: orbit,
    forcedPairs: forced,
    pair: certificate.pairIndex,
    combination: certificate.eqs.map(([i, c]) => (c === 1 ? 1 : -1) * (i + 1)),
  }
})
if (
  census.N !== 2458 ||
  census.pairs !== 1268726 ||
  census.joins !== 522 ||
  census.solutions.length !== 440 ||
  results.length !== 22 ||
  results.some((x) => x.normalizerOrbit !== 20)
)
  throw Error('unexpected cyclic census')
console.log(
  JSON.stringify(
    {
      candidates: census.N,
      compatiblePairs: census.pairs,
      numericJoins: census.joins,
      balancedShadows: census.solutions.length,
      classes: results,
    },
    null,
    2,
  ),
)
