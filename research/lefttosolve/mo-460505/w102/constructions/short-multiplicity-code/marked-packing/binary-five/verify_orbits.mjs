import fs from 'node:fs'
import { strict as assert } from 'node:assert'
import path from 'node:path'
import { fileURLToPath } from 'node:url'
const here=path.dirname(fileURLToPath(import.meta.url))
const expected=JSON.parse(fs.readFileSync(path.join(here,'binary-partial-spreads.json')))
const holes=new Set(expected.holes)
const holeMask=[...holes].reduce((m,x)=>m | (1<<x),0)>>>0
const allLines=[]
for(let x=1;x<32;x++) for(let y=x+1;y<32;y++) {
  const z=x^y
  if(z>y)allLines.push([x,y,z])
}
assert.equal(allLines.length,155)
// Check every 4-hole set with vanishing total, with no canonical coordinates.
let holeCount=0
for(let a=1;a<32;a++)for(let b=a+1;b<32;b++)for(let c=b+1;c<32;c++)if((a^b^c)>c)holeCount++
assert.equal(holeCount,1085)
const lines=allLines.filter(l=>l.every(x=>!holes.has(x)))
const masks=lines.map(l=>l.reduce((v,p)=>(v|(1<<p))>>>0,0))
const flagMasks=new Map(masks.map((m,i)=>[m,i]))
const zero=lines.map((l,i)=>l.map(x=>[x,i])).flat()
const flags=Array.from({length:32},(_,x)=>zero.filter(t=>t[0]===x).map(t=>t[1]))
const states=new Set()
const canon=a=>[...a].sort((l,r)=>l-r).join(',')
function cover(v,acc){
  if(!v){states.add(canon(acc));return}
  // Exact cover choosing the free point with fewest available candidate lines.
  let branch=null
  for(let x=1;x<32;x++){
    if(!(v&(1<<x)))continue
    const rows=flags[x].filter(k=>((v&masks[k])>>>0)===masks[k])
    if(branch===null||rows.length<branch.length)branch=rows
  }
  for(const k of branch)cover((v^masks[k])>>>0,[...acc,k])
}
cover((0xfffffffe^holeMask)>>>0,[])
const count=states.size
assert.equal(count,expected.labelled_fixed_holes)
const id=Array.from({length:32},(_,i)=>i)
const trans=[]
for(let i=0;i<5;i++)for(let j=0;j<5;j++) {
  if(i===j)continue
  const g=id.map(x=>x^(((x>>j)&1)<<i))
  if([...holes].every(x=>holes.has(g[x])))trans.push(g)
}
const enc=a=>a.join(',')
const identity=[1,2,4,8,16]
const group=new Set([enc(identity)]),work=[identity]
while(work.length) {
  const s=work.pop()
  for(const g of trans) {
    const r=s.map(x=>g[x]),k=enc(r)
    if(!group.has(k)){group.add(k);work.push(r)}
  }
}
assert.equal(group.size,9216)
const linperm=trans.map(g=>lines.map(l=>flagMasks.get(l.reduce((x,y)=>(x|(1<<g[y]))>>>0,0))))
const tally=[]
for(const r of expected.GL_classes) {
  const seed=r.binary_lines.map(l=>flagMasks.get(l.reduce((s,x)=>(s|(1<<x))>>>0,0)))
  const small=new Set([canon(seed)]),w=[seed]
  while(w.length) {
    const cur=w.pop()
    for(const g of linperm) {
      const a=cur.map(x=>g[x]),key=canon(a)
      if(!small.has(key)){small.add(key);w.push(a)}
    }
  }
  assert.equal(small.size,r.fixed_hole_orbit_size)
  for(const k of small)assert(states.delete(k),'missing or duplicated class')
  tally.push({id:r.id,orbit:small.size,stabilizer:group.size/small.size})
}
assert.equal(states.size,0)
console.log(JSON.stringify({hole_sets:holeCount,point_subspaces:allLines.length,eligible:lines.length,fixed_hole_total:count,
  group_generator_count:trans.length,stabilizer:group.size,classes:tally,total_labelled:holeCount*count},null,2))
