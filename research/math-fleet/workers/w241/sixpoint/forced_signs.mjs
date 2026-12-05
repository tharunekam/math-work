function subsets(points, size) {
  if (size === 0) return [[]]
  return points.flatMap((point, index) =>
    subsets(points.slice(index + 1), size - 1).map(rest => [point, ...rest]))
}

function audit() {
  const vertices = [0, 1, 2, 3, 4, 5]
  const triples = subsets(vertices, 3)
  const index = new Map(triples.map((value, i) => [value.join(","), i]))
  const id = triple => index.get(triple.join(","))
  const quadruples = subsets(vertices, 4).map(q => subsets(q, 3).map(id))
  const chains = subsets(vertices, 5).map(q => [0,1,2].map(i => id(q.slice(i, i+3))))
  const names = ["packet", "no_true5_chain", "first", "central", "last"]
  const runs = [null, ...names].map(omitted => ({
    omitted, models: 0, counterexamples: 0, least_counterexample: null
  }))
  const [first, central, last, proposed] =
    [[0,1,2], [1,2,3], [3,4,5], [1,2,4]].map(id)
  const total = 2 ** triples.length
  for (let coloring = 0; coloring < total; coloring++) {
    const sign = i => (coloring >>> i) & 1
    const packet = quadruples.every(([a,b,c,d]) => {
      const [p,q,r,s] = [a,b,c,d].map(sign)
      return (p === q && q === r) || (p === q && r === s) || (q === r && r === s)
    })
    const hypotheses = [packet, chains.every(q => q.some(i => sign(i) === 0)),
                        sign(first) === 1, sign(central) === 0, sign(last) === 1]
    for (let j = 0; j < runs.length; j++) {
      if (!hypotheses.every((holds, i) => holds || i === j - 1)) continue
      const row = runs[j]
      row.models++
      if (!sign(proposed)) continue
      row.counterexamples++
      if (row.least_counterexample === null) row.least_counterexample = coloring
    }
  }
  const expected = [0,18432,3,11,15,35]
  if (!runs.every((row,i) => row.counterexamples === expected[i])) {
    throw new Error("unexpected forced-sign or sharpness result")
  }
  return {assignments: total, triples, conclusion: "color(1,2,4) = false", runs}
}

console.log(JSON.stringify(audit(), null, 2))
