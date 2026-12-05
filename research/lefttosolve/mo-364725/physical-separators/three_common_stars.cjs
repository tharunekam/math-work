// Literal physical union of three row-stars in a cone over two capped circles.
// Run with node three_common_stars.cjs. All determinants use fraction-free integers.
function compute() {
  const marked = [0, 1, 2]
  const p = 20
  const triangles = []
  const rings = []
  const simplex = (...v) => v.reduce((mask, i) => mask | (1 << i), 0)
  const vertices = mask => Array.from({length: 21}, (_, i) => i).filter(i => (mask >>> i) & 1)
  function facets(mask) { return vertices(mask).map(i => mask ^ (1 << i)) }
  function incidence(r, t) {
    const index = facets(t).indexOf(r)
    return index < 0 ? 0 : 1 - 2 * (index % 2)
  }
  for (const [degree, start, cap] of [[2, 3, 18], [3, 9, 19]]) {
    const ring = []
    const outer = 3 * degree
    for (let j = 0; j < outer; j++) {
      const a = j % 3, b = (j + 1) % 3
      const x = start + j, y = start + ((j + 1) % outer)
      const mixed = simplex(a, b, x), single = simplex(b, x, y)
      ring.push(mixed, single)
      triangles.push(mixed, single, simplex(cap, x, y))
    }
    rings.push(ring)
  }
  const high = triangles.map(t => t | (1 << p))
  const middle = [...new Set(high.flatMap(facets))]
  const lower = [...new Set(middle.flatMap(facets))]
  const selected = marked.map(a => simplex(p, a))
  const H = middle.filter(t => selected.some(r => incidence(r, t)))
  const rays = H.filter(t => (t & 7) === 1 || (t & 7) === 2 || (t & 7) === 4)
  const colorRows = H.filter(t => !rays.includes(t))
  if (new Set(high).size !== 45 || H.length !== 33 || rays.length !== 30 || colorRows.length !== 3)
    throw Error("unexpected physical face counts")
  for (const r of lower) for (const t of high) {
    if (facets(t).reduce((v,c) => v + incidence(r,c)*incidence(c,t), 0)) throw Error("boundary squared")
  }
  const nonzero = rings.flat().map(t => t | (1 << p))
  if (high.filter(t => H.some(r => incidence(r,t))).length !== nonzero.length) throw Error("unexpected projected column")
  const rowOmissions = [simplex(p,0,3), simplex(p,0,9)]
  const window = [...rays.filter(t => !rowOmissions.includes(t)), simplex(p,0,1)]
  function determinant(a) {
    let prev = 1n, sign = 1n
    a = a.map(row => row.map(BigInt))
    for (let i = 0; i < a.length-1; i++) {
      let j = i
      while (j < a.length && a[j][i] === 0n) j++
      if (j === a.length) return 0n
      if (i !== j) { [a[i],a[j]] = [a[j],a[i]]; sign = -sign }
      const pivot = a[i][i]
      for (let k=i+1;k<a.length;k++) for (let l=i+1;l<a.length;l++) {
        const n = pivot*a[k][l] - a[k][i]*a[i][l]
        if (n % prev) throw Error("nonintegral Bareiss division")
        a[k][l] = n / prev
      }
      prev = pivot
    }
    return sign*a.at(-1).at(-1)
  }
  const cofactors = nonzero.map((omit, idx) => {
    const cols = nonzero.filter(t => t !== omit)
    const d = Number(determinant(window.map(r => cols.map(t => incidence(r,t)))))
    if (Math.abs(d) !== (idx < 12 ? 3 : 2)) throw Error("unexpected maximal minor")
    return idx%2 ? -d : d
  })
  if (H.some(r => nonzero.reduce((total,t,i) => total + incidence(r,t)*cofactors[i],0)))
    throw Error("full physical primitive relation")
  return {vertices:21,full_middle:middle.length,full_upper:high.length,marked_lower:selected,
    projected_rows:H.length,nonzero_columns:nonzero.length,physical_window:window,
    physical_columns:nonzero,primitive_relation:cofactors,
    bases_of_index_two:18,bases_of_index_three:12}
}
if (typeof module !== "undefined" && require.main === module) console.log(JSON.stringify(compute()))
