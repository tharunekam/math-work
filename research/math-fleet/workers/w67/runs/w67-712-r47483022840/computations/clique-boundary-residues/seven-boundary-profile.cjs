// Encode the subsets of six ordered vertices as six-bit words.
// A seven-vertex family consists of its six-vertex deletion F and link L.
function profiles(visit) {
  const count = new Uint8Array(1 << 20)
  for (let i = 1; i < count.length; i++) count[i] = count[i >> 1] + (i & 1)
  const masks = Array.from({length: 64}, (_, i) => i)
  const triples = masks.filter(x => count[x] === 3)
  const pairs = masks.filter(x => count[x] === 2)
  const inside = (family, set) => family.reduce((z, s, i) => (s & set) === s ? z | (1 << i) : z, 0)
  const fours = masks.filter(x => count[x] === 4).map(Q => inside(triples, Q))
  const perms = [], perm = []
  function build() {
    if (perm.length < 6) {
      for (let i = 0; i < 6; i++) if (!perm.includes(i)) { perm.push(i); build(); perm.pop() }
      return
    }
    const map = triples.map(T => {
      let out = 0
      for (let i = 0; i < 6; i++) if ((T >> i) & 1) out |= 1 << perm[i]
      return 1 << triples.indexOf(out)
    })
    const low = new Uint32Array(1024), high = new Uint32Array(1024)
    for (let i = 1; i < 1024; i++) {
      const bit = i & -i, j = 31 - Math.clz32(bit)
      low[i] = low[i - bit] | map[j]
      high[i] = high[i - bit] | map[j + 10]
    }
    perms.push([low, high])
  }
  build()
  const N = 1 << 15, pairMasks = triples.map(T => inside(pairs,T))
  const one = new Int32Array(N), two = new Int32Array(N), three = new Int32Array(N), base = new Uint8Array(N)
  for (let L = 0; L < N; L++) for (let i = 0; i < triples.length; i++) {
    const k = count[pairMasks[i] & L]
    if (k >= 1) one[L] |= 1 << i
    if (k >= 2) two[L] |= 1 << i
    if (k >= 3) three[L] |= 1 << i
    base[L] += k * (3 - k)
  }
  const rows = n => Array.from({length:n+1}, (_,edges) => ({edges,count:0,min:null,witness:null}))
  const six = rows(20), seven = rows(35), seen = new Uint8Array(1 << 20)
  let parents = 0, labelledParents = 0, extensions = 0, labelledExtensions = 0
  function record(row, orbit, score, F, L) {
    row.count += orbit
    if (row.min === null || score < row.min) {row.min=score; row.witness = L === null ? {F} : {F,L}}
  }
  for (let F = 0; F < seen.length; F++) {
    if (seen[F]) continue
    let score = 0, safe = true
    for (const Q of fours) {
      const k = count[Q & F]
      if (k > 3) { safe = false; break }
      score += k * (3 - k)
    }
    if (!safe) continue
    parents++
    let orbit = 0
    for (const [low, high] of perms) {
      const x = low[F & 1023] | high[F >>> 10]
      if (!seen[x]) {seen[x] = 1; orbit++}
    }
    labelledParents += orbit
    record(six[count[F]],orbit,score,F,null)
    for (let L=0; L<N; L++) {
      if (F & three[L]) continue
      const next = score + base[L] + 2 * (count[F] - count[F & one[L]] - count[F & two[L]])
      record(seven[count[F]+count[L]],orbit,next,F,L)
      if (visit) visit(F,L,orbit,count[F]+count[L],next,one[L],two[L],three[L],count)
      labelledExtensions += orbit
      extensions++
    }
  }
  function hull(rows) {
    const h = []
    for (const q of rows.filter(q => q.count)) {
      while(h.length >= 2) {
        const a = h[h.length-2], b = h[h.length-1]
        if ((b.min-a.min)*(q.edges-b.edges)<(q.min-b.min)*(b.edges-a.edges)) break
        h.pop()
      }
      h.push(q)
    }
    return h.map(q => [q.edges,q.min])
  }
  return {parents,labelledParents,extensions,labelledExtensions,six:six.filter(q=>q.count),
    seven:seven.filter(q=>q.count),sixHull:hull(six),sevenHull:hull(seven)}
}

if (typeof module !== 'undefined') {
  module.exports = {profiles}
  if (require.main === module) console.log(JSON.stringify(profiles(),null,2))
}
