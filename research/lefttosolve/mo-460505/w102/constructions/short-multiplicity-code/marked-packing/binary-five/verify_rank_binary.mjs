import fs from 'node:fs'
import {strict as assert} from 'node:assert'
import path from 'node:path'
import {fileURLToPath} from 'node:url'
const here=path.dirname(fileURLToPath(import.meta.url))
const p=JSON.parse(fs.readFileSync(path.join(here,'rank-3.json')))
const sort=a=>a.sort((i,j)=>i-j)
const sig=v=>[...v].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0})
function blocks(lines) {
  const f=new Map()
  for(const l of lines) for(let t=0;t<32;t++) {
    const b=sort([0,...l].map(v=>v^t));f.set(b.join(),b)
  }
  return sig(f.values())
}
const id=Array.from({length:32},(_,x)=>x)
const old=blocks(p.binary_lines)
const seen=new Set()
let n=0
for(const u of [1,2,3])for(const v of [1,2,3])if(u!==v)
for(let a=4;a<8;a++)for(let b=8;b<32;b++)for(let c=8;c<32;c++)if((b>>3)!==(c>>3)) {
  const tr=id.map(x=>[u,v,a,b,c].reduce((w,y,i)=>(x>>i)&1?w^y:w,0))
  const lines=sig(p.binary_lines.map(l=>sort(l.map(x=>tr[x]))))
  const key=lines.join(';');if(seen.has(key))continue;seen.add(key)
  const listing=new Set(blocks(lines).map(b=>b.join()))
  const physical=old.map(l=>sort(l.map(x=>tr[x])))
  for(const block of physical)assert(listing.has(block.join()))
  const nodes=[]
  for(const nd of p.nodes) {
    let known=new Set()
    if(nd.rule==='seed') {
      assert(nd.premises.length<=6)
      known=new Set(nd.premises.map(x=>tr[x]))
    } else {
      assert.equal(nd.rule,'equal6-disjoint-blocks')
      const [a,b,c,d]=nd.premises
      assert(physical[c].every(x=>!physical[d].includes(x)))
      for(const i of [...physical[c],...physical[d]])assert(nodes[a].has(i)&&nodes[b].has(i))
      known=new Set([...nodes[a],...nodes[b]])
    }
    for(const [idx,j] of nd.closure_steps) {
      assert.deepEqual(physical[idx].filter(x=>!known.has(x)),[tr[j]])
      known.add(tr[j]);n++
    }
    assert.deepEqual(known,new Set(nd.known.map(x=>tr[x])))
    nodes.push(known)
  }
  assert.equal(nodes.at(-1).size,32)
  assert.equal(listing.size,72)
}
assert.equal(seen.size,1536)
console.log(JSON.stringify({class:3,fixed_hole_designs_replayed:seen.size,
    joins_per_design:n/seen.size,total_coordinate_joins:n,
    ordinary_slots_required:648,rank_six_ordinary_slots_upper:364},null,2))
