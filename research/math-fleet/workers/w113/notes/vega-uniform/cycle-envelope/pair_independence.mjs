import {readFileSync} from 'node:fs'
import {createHash} from 'node:crypto'

function pairSpectrum(rows) {
  const check = (p, message) => { if (!p) throw new Error(message) }
  const pop = m => { let n = 0; for (; m; m &= m - 1) n++; return n }
  const vertices = Array.from({length:13}, (_,i) => i)
  const masks = Array.from({length:8192}, (_,i) => i)
  check(vertices.every(i => !(rows[i] & (1 << i)) && vertices.every(j => ((rows[i] >> j) & 1) === ((rows[j] >> i) & 1))), "undirected loopless graph")
  const independent = masks.filter(m => vertices.every(i => !(m & (1 << i)) || !(m & rows[i])))
  const cycles = masks.filter(m => pop(m) === 5 && vertices.every(i => !(m & (1 << i)) || pop(m & rows[i]) === 2))
  const maximum = independent.filter(m => pop(m) === 5)
  const maximal = independent.filter(m => !independent.some(k => m !== k && (m & k) === m))
  check(independent.length === 177 && cycles.length === 66 && maximum.join() === "3139,3340,4268,4739", "set census")
  check(independent.every(m => pop(m) <= 5), "universal cardinality bound")
  const histogram = list => list.reduce((h,k) => ({...h,[k]:(h[k] || 0)+1}), {})
  const lines = cycles.map(c => {
    check(independent.every(m => pop(c&m) <= 2), "cycle upper bound")
    const interior = maximum.filter(m => pop(c&m) === 2)
    return {cycle:c, optimal:interior, zero:independent.filter(m => pop(c&m) === 2).length, code:maximum.reduce((s,m,i)=>s+(interior.includes(m)?1<<i:0),0)}
  })
  const pairRows = [], exceptions = []
  let compared = 0
  for (const [i,first] of lines.entries()) {
    let row = ""
    for (const second of lines.slice(i+1)) {
      const shared = maximum.find(m => first.optimal.includes(m) && second.optimal.includes(m))
      row += shared === undefined ? "-" : String.fromCharCode(65+maximum.indexOf(shared))
      for (const m of independent) {
        const a=pop(m), b=pop(first.cycle&m), c=pop(second.cycle&m)
        check(a<=5 && b<=2 && c<=2 && (shared !== undefined || a<5 || b<2 || c<2),"pair upper")
        compared++
      }
      if (shared === undefined) {
        const orient = first.code===5 ? [first.cycle,second.cycle] : [second.cycle,first.cycle]
        const triple = m => [pop(m),pop(orient[0]&m),pop(orient[1]&m)].join()
        check([312,3139,3340].every(m=>independent.includes(m)), "exception independent witnesses")
        check(triple(312)==="4,2,2" && triple(3139)==="5,2,1" && triple(3340)==="5,1,2", "exception optimal profiles")
        exceptions.push(orient)
      }
    }
    pairRows.push(row)
  }
  check(compared === 379665 && exceptions.length === 4, "all unordered pairs")
  return {vertex_neighbor_masks:rows,independent_subsets:independent.length,maximal_independent_sets:maximal,maximum_cardinality:5,five_sets:maximum,induced_pentagons:cycles.length,uniform_ray:{interior_maximizer_count_histogram:histogram(lines.map(l=>l.optimal.length)),pentagon_boundary_maximizer_count_histogram:histogram(lines.map(l=>l.zero)),witness_class_histogram:histogram(lines.map(l=>l.code)),interior_incidences:lines.reduce((n,l)=>n+l.optimal.length,0),lines},two_pentagon_faces:{unordered_distinct_pairs:2145,independent_set_pair_comparisons:compared,common_maximizer:2145-exceptions.length,exceptional_pairs_first_class_5:exceptions,exceptional_profile_witness_masks:[312,3139,3340],common_witness_key:"The upper triangular row for cycle i begins at j=i+1. A/B/C/D index five_sets; - denotes an exceptional pair.",common_witness_triangle:pairRows}}
}

const url=new URL('../../c00-sharpness/C00PrimitiveGuard.lean', import.meta.url)
const source=readFileSync(url)
if (createHash('sha256').update(source).digest('hex') !== '680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b') throw new Error('unexpected graph source')
const section=source.toString().split('def rowMask')[1].split('def capacity0')[0]
const rows=Array.from(section.matchAll(/^\s*\| (\d+) => (\d+)\s*$/gm),g=>[Number(g[1]),Number(g[2])])
if(rows.length!==13 || rows.some(([i],j)=>i!==j)) throw new Error('invalid row indices')
process.stdout.write(JSON.stringify(pairSpectrum(rows.map(x=>x[1])),null,2)+'\n')
