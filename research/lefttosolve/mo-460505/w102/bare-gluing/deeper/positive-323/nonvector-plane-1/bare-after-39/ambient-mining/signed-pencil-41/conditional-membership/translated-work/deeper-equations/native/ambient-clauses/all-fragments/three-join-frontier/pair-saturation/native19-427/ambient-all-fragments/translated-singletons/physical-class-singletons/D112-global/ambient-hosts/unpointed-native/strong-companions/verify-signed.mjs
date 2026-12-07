import fs from 'node:fs'
import path from 'node:path'
import zlib from 'node:zlib'
import crypto from 'node:crypto'
import {strict as assert} from 'node:assert'
import {fileURLToPath} from 'node:url'
const dir=path.dirname(fileURLToPath(import.meta.url))
const pilot=path.resolve(dir,'../../restored-native-pilot')
const [signed,geom,corpus]=process.argv.slice(2)
const load=f=>JSON.parse(fs.readFileSync(f))
const result=load(signed),g=load(geom)
assert(result.all_hosts_signed_simultaneously)
const sig=c=>crypto.createHash('sha256').update(c).digest('hex')
assert.equal(sig(fs.readFileSync(geom)),result.input_geometric_witness_sha256)
const maskdoc=load(path.join(pilot,'D112-signed-bare665610.json')),mask=zlib.inflateSync(Buffer.from(maskdoc.bitmask_zlib_base64,'base64'))
assert.equal(sig(mask),'20b9b2cb7cb42081f3668378b39449a11e99bc17035a59e46825241b60a34688')
const sum=(a,b)=>a+b===0?0:((a%3+b%3)%3)+3*sum(Math.floor(a/3),Math.floor(b/3))
const neg=x=>sum(x,x),sub=(a,b)=>sum(a,neg(b)),rep=x=>Math.min(x,neg(x))
const selected=new Set(),known=new Map()
const code=(a,s)=>2187*Math.min(a,rep(sum(a,s)),rep(sub(a,s)))+s
for(const l of fs.readFileSync(path.join(pilot,'D112-signed.txt'),'utf8').trim().split('\n')){
  const [a,s]=l.trim().split(/\s+/).map(Number);known.set(a,s);selected.add(code(a,s))
}
let joins=0,triangles=0
for(const d of g.fixed_shorts){selected.add(2187*d);assert(!known.has(d)||known.get(d)===0)}
for(const spec of result.local_signed_tables){
 const plane=g.selected_planes.find(p=>p.host===spec.h&&p.quad===spec.q)
 assert(plane)
 const D=new Map(spec.D), dirs=new Set(plane.axes),sh=new Set(plane.marked)
 assert(D.size===13&&D.size===dirs.size&&[...D.keys()].every(k=>dirs.has(k)))
 const xyz=[0,...dirs,...[...dirs].map(neg)].sort((a,b)=>a-b)
 assert.equal(new Set(xyz).size,27)
 const localPair=Array.from({length:27},()=>Array(27).fill(-1))
 for(const [a,s] of D) {
   assert.equal(s===0,sh.has(a));assert(!known.has(a)||known.get(a)===s)
   known.set(a,s);selected.add(code(a,s));const k=2187*a+s;assert.equal(mask[k>>3]&(1<<(k%8)),0)
 }
 for(let i=0;i<27;i++)for(let j=i+1;j<27;j++){
   const x=xyz[i],y=xyz[j],v=D.get(rep(sub(x,y))),k=xyz.indexOf(sub(v,sum(x,y)))
   assert(k>=0&&k!==i&&k!==j)
   localPair[i][j]=localPair[j][i]=k;joins++
 }
 for(let i=0;i<27;i++)for(let j=0;j<27;j++)if(i!==j)assert.equal(localPair[i][localPair[i][j]],j)
 for(let i=1;i<27;i++)for(let j=i+1;j<27;j++)if(localPair[i][j]!==0){
   let reached=[0,i,j]
   for(let n=1;n<reached.length;n++) for(let m=0;m<n;m++) {
     const k=localPair[reached[n]][reached[m]];if(!reached.includes(k))reached.push(k)
   }
   assert.equal(reached.length,27);triangles++
 }
}
assert.equal(result.local_signed_tables.length,g.selected_planes.length)
let scanned=null
if(corpus) {
 const doc=load(corpus),raw=zlib.inflateSync(Buffer.from(doc.uleb_zlib_base64,'base64'))
 assert.equal(sig(raw),'f76ae6892e2ed3cff141982c32f8e6b751601ce7a30aa798ca3feda880770e1e')
 let pos=0;const next=()=>{let a=0,k=0,b;do{b=raw[pos++];a+=(b&127)*2**k;k+=7}while(b>=128);return a}
 let nrecords=0,npairs=0
 while(pos<raw.length){
   const root=next(),n=next();let key=0
   for(let i=0;i<n;i++){key+=next();assert(!(selected.has(root)&&selected.has(key)))}
   nrecords++;npairs+=n
 }
 assert.equal(npairs,doc.directed_pairs);assert.equal(pos,raw.length);scanned=[nrecords,npairs,doc.distinct_unordered_pairs]
}
console.log(JSON.stringify({groups:g.covered_groups,hosts:g.selected_planes.length,joins,triangles,signedFamiliesIncludingFixed:selected.size,
  streamedCompanions:scanned,physicalTableFileSha256:sig(fs.readFileSync(signed))}))
