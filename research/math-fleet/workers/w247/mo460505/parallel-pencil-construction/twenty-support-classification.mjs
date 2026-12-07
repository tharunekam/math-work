function classifyTwenty() {
  const orderThree = [
    [0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0],
  ]
  const cells = Array.from({length:27}, (_,i) =>
    [Math.floor(i/9), Math.floor(i/3)%3, i%3])
  const tables = [], current = []
  const counts = Array.from({length:3}, () => [0,0,0])
  function chooseTable(start) {
    if (current.length === 6) {
      const marginal = Array(27).fill(0)
      for (const cell of current) {
        const [a,b,c] = cells[cell]
        marginal[3*a+b]++
        marginal[9+3*a+c]++
        marginal[18+3*b+c]++
      }
      tables.push({cells:current.slice(), marginal})
      return
    }
    for (let cell=start; cell<27; cell++) {
      const coord = cells[cell]
      if (coord.some((x,i) => counts[i][x]===2)) continue
      coord.forEach((x,i) => counts[i][x]++)
      current.push(cell)
      chooseTable(cell+1)
      current.pop()
      coord.forEach((x,i) => counts[i][x]--)
    }
  }
  chooseTable(0)
  const byMarginal = new Map(tables.map((t,i) => [t.marginal.join(','),i]))
  const byCells = new Map(tables.map((t,i) => [t.cells.join(','),i]))
  if (tables.length !== 900 || byMarginal.size !== 900) throw Error('table count')
  const pointRelabelings = []
  for (const p of orderThree) for (const q of orderThree) for (const r of orderThree) {
    for (const swap of [false,true]) {
      const map = cells.map(([a,b,c]) =>
        9*p[a] + (swap ? 3*r[c]+q[b] : 3*q[b]+r[c]))
      pointRelabelings.push(tables.map(t => byCells.get(
        t.cells.map(c => map[c]).sort((x,y)=>x-y).join(','))))
    }
  }
  function buildSingles(table,kind) {
    return tables[table].cells.map(cell => {
      const [a,b,c] = cells[cell]
      if (kind===2) return (7^(1<<a)) | (1<<(3+b)) | (1<<(6+c)) | (3<<9)
      return (1<<a) | ((7^(1<<b))<<3) | ((7^(1<<c))<<6) | (1<<(9+kind))
    })
  }
  const key = (i,j,k) => (900*i+j)*900+k
  const seen = new Set, models = [], common = [63,455]
  let orderedTriplesOfTables = 0
  for (let i=0; i<tables.length; i++) for (let j=0; j<tables.length; j++) {
    const target = tables[i].marginal.map((x,h) => 2-x-tables[j].marginal[h])
    if (target.some(x=>x<0)) continue
    const k = byMarginal.get(target.join(','))
    if (k===undefined) continue
    orderedTriplesOfTables++
    if (seen.has(key(i,j,k))) continue
    const orbit = new Set
    for (const g of pointRelabelings) {
      orbit.add(key(g[i],g[j],g[k]))
      orbit.add(key(g[i],g[k],g[j]))
    }
    for (const point of orbit) seen.add(point)
    const singles = [...buildSingles(i,2), ...buildSingles(j,0), ...buildSingles(k,1)]
      .sort((a,b)=>a-b)
    const blocks = [...common,...common,...singles]
    for (let a=0; a<11; a++) for (let b=0; b<=a; b++) {
      const count = blocks.filter(m => (m>>a&1) && (m>>b&1)).length
      if (count !== (a===b ? 12 : 6)) throw Error('unbalanced group pair')
    }
    models.push({index:models.length,tables:[i,j,k],orbit:orbit.size,common,singles})
  }
  if (orderedTriplesOfTables !== 24696 || seen.size !== 24696 || models.length !== 52)
    throw Error('unexpected classification size')
  return {sixTripleTables:tables.length,orderedTriplesOfTables,
    pointRelabelingGroupOrder:864,arrangements:models.length,models}
}
console.log(JSON.stringify(classifyTwenty(),null,2))
