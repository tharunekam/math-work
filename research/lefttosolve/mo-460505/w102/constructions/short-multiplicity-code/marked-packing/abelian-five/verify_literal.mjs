import {strict as assert} from 'node:assert'
import fs from 'node:fs'
import path from 'node:path'
import {fileURLToPath} from 'node:url'
const root=path.dirname(fileURLToPath(import.meta.url))
const reports=[]
const seq=n=>Array.from({length:n},(_,i)=>i)
const sum=a=>a.reduce((x,y)=>x+y,0)
const sort=a=>a.sort((x,y)=>x-y)
const fmt=q=>q.join(',')
const ix=(x,y)=>y*(y-1)/2+x
const pbit=seq(496).map(j=>1n<<BigInt(j))
const maskPts=b=>b.reduce((v,p)=>(v|(1<<p))>>>0,0)
const findDims=fs.readdirSync(root).filter(f=>f.startsWith('classes-')&&f.endsWith('.json'))
for(const f of findDims) {
 const spec=JSON.parse(fs.readFileSync(path.join(root,f))),dims=spec.moduli
 let m=1;const shift=dims.map(d=>{const v=m;m*=d;return v});assert.equal(m,32)
 const pts=seq(m),decode=x=>shift.map((s,i)=>Math.floor(x/s)%dims[i]),enc=a=>sum(a.map((d,i)=>d*shift[i]))
 const add=(x,y)=>enc(decode(x).map((d,i)=>(d+decode(y)[i])%dims[i]))
 const plus=pts.map(x=>pts.map(y=>add(x,y)))
 const all=new Map()
 for(let a=0;a<29;a++)for(let b=a+1;b<30;b++)for(let c=b+1;c<31;c++)for(let d=c+1;d<32;d++) {
   const q=[a,b,c,d];all.set(maskPts(q),q)
 }
 const linear=[],orbitId=new Map(),lengths={}
 while(all.size) {
   const q=all.values().next().value
   const members=new Map()
   for(const t of pts){const v=sort(q.map(x=>plus[x][t]));members.set(maskPts(v),v)}
   let bits=0n,linearOK=true
   for(const [v,b] of members) {
     assert(all.delete(v))
     const pairs=[]
     for(let i=0;i<4;i++)for(let j=0;j<i;j++)pairs.push(pbit[ix(b[j],b[i])])
     const pairmask=pairs.reduce((x,y)=>x|y,0n)
     if(bits&pairmask)linearOK=false
     bits|=pairmask
   }
   const desc=members.size+'/'+linearOK;lengths[desc]=(lengths[desc]??0)+1
   if(linearOK) {
     const idx=linear.length
     linear.push({len:members.size,bits,q})
     for(const v of members.keys())orbitId.set(v,idx)
   }
 }
 const sub=linear.map((r,i)=>[r,i]).filter(([r,i])=>r.len===8).map(z=>z[1])
 const full=linear.map((r,i)=>[r,i]).filter(([r,i])=>r.len===32).map(z=>z[1])
 assert(linear.every(r=>r.len===8||r.len===32))
 const named=new Set(),counts=[0,0,0],sCounts=[0,0,0],profiles=[[1,2],[5,1],[9,0]]
 for(const [k,[ns,nf]] of profiles.entries()) {
   const visit=(i,selected,used)=>{
     if(selected.length===ns) {
       sCounts[k]++
       const F=full.filter(j=>(linear[j].bits&used)===0n)
       if(nf===0){named.add(fmt(sort([...selected])));counts[k]++}
       if(nf===1)for(const j of F){named.add(fmt(sort([...selected,j])));counts[k]++}
       if(nf===2)for(let u=0;u<F.length;u++)for(let v=u+1;v<F.length;v++)
         if(!(linear[F[u]].bits&linear[F[v]].bits)){named.add(fmt(sort([...selected,F[u],F[v]])));counts[k]++}
       return
     }
     for(let j=i;j<sub.length;j++) {
       const t=sub[j];if(!(linear[t].bits&used))visit(j+1,[...selected,t],used|linear[t].bits)
     }
   }
   visit(0,[],0n)
 }
 assert.deepEqual(counts,spec.labelled_translation_designs_by_1_5_9)
 assert.deepEqual(sCounts,spec.compatible_subgroup_selections_by_1_5_9)
 assert.equal(named.size,spec.total)
 // Construct automorphisms from elementary transvections, unit scales and
 // equal-factor swaps; verify their generated order independently.
 const gens=[]
 const ref=dims.map((d,i)=>i)
 for(const i of ref) {
   for(let unit=3;unit<dims[i];unit+=2)gens.push(pts.map(x=>{const a=decode(x);a[i]=unit*a[i]%dims[i];return enc(a)}))
   for(const j of ref)if(i!==j){
     const k=Math.max(1,dims[i]/dims[j])
     gens.push(pts.map(x=>{const a=decode(x);a[i]=(a[i]+k*a[j])%dims[i];return enc(a)}))
     if(i<j&&dims[i]===dims[j])gens.push(pts.map(x=>{const a=decode(x);[a[i],a[j]]=[a[j],a[i]];return enc(a)}))
   }
 }
 const expandBasis=b=>b.reduce((key,x)=>32*key+x,0)
 const generated=new Set([expandBasis(shift)]), todo=[shift]
 while(todo.length) {
   const basis=todo.pop()
   for(const g of gens) {
     const v=basis.map(x=>g[x]),k=expandBasis(v);if(!generated.has(k)){generated.add(k);todo.push(v)}
   }
 }
 assert.equal(generated.size,spec.automorphisms)
 const perm=gens.map(g=>linear.map(L=>orbitId.get(maskPts(L.q.map(x=>g[x])))))
 for(const p of perm)assert(!p.includes(undefined)&&new Set(p).size===linear.length)
 let checked=0
 for(const r of spec.classes){
   const start=sort([...r.coset_subgroups,...r.full_bases].map(q=>orbitId.get(maskPts(q))))
   const work=[start],images=new Set([fmt(start)])
   while(work.length){
     const s=work.pop()
     for(const p of perm){const v=sort(s.map(x=>p[x])),k=fmt(v);if(!images.has(k)){images.add(k);work.push(v)}}
   }
   assert.equal(images.size,r.labelled_orbit_size)
   assert.equal(generated.size/images.size,r.automorphism_stabilizer)
   for(const k of images)assert(named.delete(k))
   checked+=images.size
 }
 assert.equal(named.size,0)
 reports.push({moduli:dims,all_quadruples:35960,orbit_lengths_and_linearity:lengths,counts,coset_packings:sCounts,
   automorphisms:generated.size,designs_rechecked:checked,checked_classes:spec.classes.length})
}
console.log(JSON.stringify(reports,null,2))
