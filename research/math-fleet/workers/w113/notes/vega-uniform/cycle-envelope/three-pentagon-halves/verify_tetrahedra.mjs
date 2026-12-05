import {readFileSync} from 'node:fs'
import {dirname,join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'

function readTetrahedra(guard,census,table,slices,splits){
  const fail=(ok,msg)=>{if(!ok)throw Error(msg)}
  const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map((m,i)=>{fail(i===Number(m[1]),'Original row index');return Number(m[2])})
  const R=Array.from({length:13},(_,i)=>i),bit=(m,i)=>m>>i&1,pop=m=>m?1+pop(m&(m-1)):0
  const cycles=Array.from({length:8192},(_,i)=>i).filter(m=>pop(m)===5&&R.every(i=>!bit(m,i)||pop(m&rows[i])===2))
  fail(cycles.length===66&&JSON.stringify(cycles)===JSON.stringify(census),'Original induced pentagon census')
  const den=table.map(x=>2*x.reduce((a,b)=>a+b,0)),A=table.map(x=>R.map(i=>R.reduce((s,j)=>s+bit(rows[i],j)*x[j],0)))
  const used=new Set(),fit=new Set(),pair=new Set(),seen=new Set(),bisectors=new Set()
  let pieces=0,direct=0
  const permutations=(i,j,k)=>[i,j,k].sort((a,b)=>a-b).join(',')
  function triple(i,j,k){
    fail([i,j,k].every(a=>Number.isInteger(a)&&a>=0&&a<66)&&new Set([i,j,k]).size===3,'Invalid triple')
    const key=permutations(i,j,k);fail(!seen.has(key),'Duplicate triple');seen.add(key)
  }
  function piece(caps,points){
    fail(points.length===4&&caps.length===4,'Four corners required')
    pieces++
    for(let h=0;h<4;h++){
      const i=points[h],v=table[i],d=den[i],cap=caps[h]
      fail(v&&v.length===13&&v.every(x=>Number.isInteger(x)&&x>=0),'Invalid vector')
      if(cap==='U')fail(d===26&&v.every(x=>x<=2),'Uniform capacity')
      else if(typeof cap==='number')fail(d===10&&v.every((x,k)=>x<=2*bit(cycles[cap],k)),'Pentagon capacity')
      else fail(d===20&&v.every((x,k)=>x<=2*(bit(cycles[cap[0]],k)+bit(cycles[cap[1]],k))),'Midpoint capacity')
      fit.add(JSON.stringify(cap)+':'+i);used.add(i)
      for(let l=0;l<4;l++){
        const j=points[l],prod=R.reduce((s,k)=>s+v[k]*A[j][k],0)
        fail(25*prod<=d*den[j],'Original mixed edge bound')
        pair.add(Math.min(i,j)+','+Math.max(i,j))
      }
    }
  }
  for(const slice of slices)for(const [i,j,k,...pt] of slice){
    fail(i<j&&j<k,'Unsorted direct triple');triple(i,j,k);piece(['U',i,j,k],pt);direct++
  }
  for(const [i,j,k,h,t] of splits){
    fail(i<j,'Midpoint order');triple(i,j,k);bisectors.add(i+','+j)
    piece(['U',i,k,[i,j]],h);piece(['U',j,k,[i,j]],t)
  }
  fail(seen.size===66*65*64/6,'Incomplete cover')
  return {cycles:cycles.length,triple_faces:seen.size,single_tetrahedra:direct,bisected_faces:splits.length,distinct_bisectors:bisectors.size,tetrahedra:pieces,used_half_vectors:used.size,distinct_corner_fits:fit.size,distinct_unordered_vector_products:pair.size,ordered_controls:16*pieces,checked_coordinate_bounds:4*13*pieces}
}

const dir=dirname(fileURLToPath(import.meta.url))
const read=(path)=>readFileSync(path,'utf8')
const digest=(s)=>createHash('sha256').update(s).digest('hex')
const registry=JSON.parse(read(join(dir,'registry.json')))
const guard=read(process.argv[2])
if(digest(guard)!==registry.original_guard)throw Error('Original guard does not match')
function checked(name,sha){const data=read(join(dir,name));if(digest(data)!==sha)throw Error(name);return JSON.parse(data)}
const core=checked('corners-and-bisections.json',registry.corner_certificate_sha256)
const slices=registry.direct_chunks.map(s=>{const x=checked(s.file,s.sha256);if(x.length!==s.rows)throw Error(s.file);return x})
const verified=readTetrahedra(guard,core.cycles,core.integer_points,slices,core.splits)
if(JSON.stringify(verified)!==JSON.stringify(registry.counts))throw Error('Census mismatch')
process.stdout.write(JSON.stringify(verified,null,2)+'\n')
