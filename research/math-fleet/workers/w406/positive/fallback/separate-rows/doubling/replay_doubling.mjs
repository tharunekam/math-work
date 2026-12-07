import fs from "node:fs"
function replay(source) {
  const array = name => {
    const start = source.indexOf("private def " + name + " : Array ℕ := #[")
    if (start < 0) throw Error("Missing " + name)
    const data = source.slice(source.indexOf("#[", start) + 2, source.indexOf("]", start))
    return data.split(",").map(s => BigInt(s.trim()))
  }
  const atoms = array("atoms"), divisors = array("divisors")
  const records = array("records").map((word, index) => {
    let rest = word
    const read = () => {
      let value = 0n
      for (let shift = 0n; shift < 224n; shift += 7n) {
        const b = rest & 255n
        rest >>= 8n
        value += (b & 127n) << shift
        if (b < 128n) return value
      }
      throw Error("Truncated integer at row " + index)
    }
    const level = read(), power = read(), n = Number(read())
    const factors = Array.from({length: n}, () => atoms[Number(read())])
    const D = 1n << power
    const lower = factors.reduce((a, b) => a > b ? a : b)
    const z = read()
    if (z === 0n) {
      if (rest || !(D >= 6n * factors.reduce((a, b) => a * b, 1n))) throw Error("Terminal " + index)
      return {index, level, D, lower, factors, z, children: []}
    }
    const H = read(), e = read(), scale = 1n << read()
    const rate = (2n * scale + H - 2n) / (H - 1n)
    const costs = factors.map(() => read() + rate)
    const ds = Array.from({length: Number(read())}, () => divisors[Number(read())])
    const children = Array.from({length: Number(read())}, () => Number(read()))
    if (rest) throw Error("Trailing row fields " + index)
    return {index, level, D, lower, factors, z, H, e, scale, rate, costs, ds, children}
  })
  const key = (b, D, fs) => [b,D,...[...fs].sort((x,y) => x<y?-1:x>y?1:0)].join("/")
  const expect = (p, text) => { if (!p) throw Error(text) }
  const excluded = q => q === 23n || q === 137n || q === 547n
  const size = n => n.toString(2).length
  const out = {rows:records.length,priced:0,terminal:0,subsets:0,price_univ:0,
    edge_univ:0,special_univ:0,price_doublings:0,edge_doublings:0,
    live_prices:0,paid:0,price_composites:0,live_edges:0,edges:0,edge_composites:0,
    exceptional_window:0,exceptional_residue:0,groups_compared:0}
  for (const r of records) {
    if (!r.z) { out.terminal++; continue }
    out.priced++
    const {index, lower, factors, H, D, z, ds, costs, scale} = r
    const local = new Map(r.children.map(j => {
      const c = records[j]
      expect(j<index && c.level+1n===r.level, "Child order")
      return [key(c.lower,c.D,c.factors), j]
    }))
    const visited = new Set()
    const composite = q => ds.some(d => 1n < d && d < q && q % d === 0n)
    const mP=size(H+1n), mE=size(z+1n)
    for (let mask=0; mask < 2**factors.length; mask++) {
      let base=1n, total=0n; const kept=[]
      for(let k=0;k<factors.length;k++) {
        if(mask & (1<<k)) { base*=factors[k]; total+=costs[k] }
        else kept.push(factors[k])
      }
      out.subsets++; out.price_univ+=mP;out.edge_univ+=mE;out.special_univ+=2
      const special=6n*base-1n
      const lo=lower+1n<z?lower+1n:z, hi=z-1n>H?z-1n:H
      if (lo<=special && special<=hi) {out.exceptional_window++;if(special%2097152n===1n)out.exceptional_residue++}
      // Compare the original finite-index domains and the pruned recurrence by exact (k,q) lists.
      const brute = (m,lowerQ,upperQ) => {
        const out=[]
        for (let k=1;k<m;k++) {
          const q=(1n<<BigInt(k))*base-1n
          if (lowerQ<=q && q<=upperQ) out.push([k,q])
        }
        return out
      }
      for (const [mode, m, upper, minQ] of [["price",mP,H+1n,z],["edge",mE,z,lower+1n]]) {
        const reference=brute(m,minQ,upper-1n)
        let cursor=0
        for(let k=1, product=2n*base;k<=m && product<=upper;k++,product*=2n) {
          if(mode==="price")out.price_doublings++;else out.edge_doublings++
          const q=product-1n
          if(q<minQ)continue
          expect(reference[cursor]?.[0]===k && reference[cursor]?.[1]===q, "Domain difference at row "+index)
          cursor++
          if(mode==="price" && mask) {
            out.live_prices++
            if(2n*scale <= (q-1n)*total)out.paid++
            else {expect(composite(q),"Price "+index+"/"+q);out.price_composites++}
          }
          if(mode==="edge" && !excluded(q)) {
            out.live_edges++
            const child=local.get(key(q,D*(1n<<BigInt(k)),[...kept,q]))
            if(child!==undefined){out.edges++;visited.add(child)}
            else {expect(composite(q),"Edge "+index+"/"+q);out.edge_composites++}
          }
        }
        expect(cursor===reference.length,"Missing qualified finite index at row "+index)
        out.groups_compared++
      }
    }
    expect(visited.size===local.size,"Unused child "+index)
  }
  expect(out.priced===2214 && out.terminal===712 && out.edges===2922
    && out.exceptional_residue===0,"Unreconciled proof")
  return out
}
console.log(JSON.stringify(replay(fs.readFileSync(process.argv[2],"utf8")),null,2))
