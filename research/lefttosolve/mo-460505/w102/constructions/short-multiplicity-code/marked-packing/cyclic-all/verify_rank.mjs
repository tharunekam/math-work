import fs from 'node:fs'
import { strict as assert } from 'node:assert'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
const here=path.dirname(fileURLToPath(import.meta.url))
const catalogue=JSON.parse(fs.readFileSync(path.join(here,'regular-cyclic-32-certificates.json')))
function blocks(bases) {
  const unique=new Map()
  for(const b of [[0,8,16,24],...bases]) for(let i=0;i<32;++i) {
    const v=b.map(x=>(x+i)%32).sort((a,b)=>a-b)
    unique.set(v.join(),v)
  }
  return [...unique.values()].sort((a,b)=>{
    for(let i=0;i<4;++i) if(a[i]!==b[i]) return a[i]-b[i]
    return 0
  })
}
function unpack(m){return Array.from({length:32},(_,i)=>i).filter(i=>(m>>>i)&1)}
const subset=(a,b)=>a.every(x=>b.has(x))
const reports=[]
const dir=path.join(here,'rank-classes')
for(const f of fs.readdirSync(dir).filter(f=>f.endsWith('.json')).sort()) {
  const proof=JSON.parse(fs.readFileSync(path.join(dir,f)))
  const types=catalogue.packings.filter(r=>r.class_id===proof.class)
  assert.equal(types.length,16)
  const pl=blocks(proof.bases)
  for(const inst of types) {
    const tr=x=>x*inst.multiplier%32
    const donor=blocks(inst.full_bases)
    const ib=pl.map(p=>donor.findIndex(d=>subset(p.map(tr),new Set(d))))
    assert.equal(new Set(ib).size,72);assert(!ib.includes(-1))
    const B=i=>donor[ib[i]]
    const nodes=[]
    for(const node of proof.nodes) {
      const d=node.premises
      let known,upper
      if(node.rule==='seed') {
        known=new Set(d.map(tr));assert.equal(known.size,d.length);upper=d.length
      } else {
        const A=nodes[d[0]],C=nodes[d[1]]
        const overlap=new Set([...A.known].filter(x=>C.known.has(x)))
        known=new Set([...A.known,...C.known])
        if(node.rule==='equal6-disjoint-blocks') {
          assert(subset(B(d[2]),overlap)&&subset(B(d[3]),overlap))
          assert(B(d[2]).every(x=>!B(d[3]).includes(x)))
          upper=A.upper+C.upper-6
        } else if(node.rule==='glue5-pair-lines') {
          const p=unpack(d[3]).map(tr),q=unpack(d[5]).map(tr)
          assert.equal(p.length,2);assert.equal(q.length,2)
          assert.equal(new Set([...p,...q]).size,4)
          assert(d[2]!==d[4] && subset(p,new Set(B(d[2]))) && subset(q,new Set(B(d[4]))))
          assert(subset([...p,...q],overlap));upper=A.upper+C.upper-4
        } else if(node.rule==='glue5-five-points'){
          const p=unpack(d[2]).map(tr);assert.equal(p.length,5);assert(subset(p,overlap))
          upper=A.upper+C.upper-4
        } else throw Error('unknown rule')
      }
      assert(upper<=node.upper_rank)
      for(const [i,p] of node.closure_steps){
        const fresh=B(i).filter(x=>!known.has(x))
        assert.deepEqual(fresh,[tr(p)])
        known.add(tr(p))
      }
      assert.deepEqual(known,new Set(node.known.map(tr)))
      nodes.push({known,upper})
    }
    const last=nodes.at(-1);assert(last.upper<=6)
    const contained=pl.map((v,i)=>i).filter(i=>subset(B(i),last.known))
    assert.deepEqual(contained,proof.full_blocks)
    assert(contained.length>=18)
  }
  reports.push({class:proof.class,instances:types.length,rank_nodes:proof.nodes.length,
    positive_steps:proof.nodes.reduce((n,r)=>n+r.closure_steps.length,0),end_blocks:proof.full_blocks.length})
}
console.log(JSON.stringify(reports,null,2))
