import {mkdirSync, readFileSync, writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {createHash} from 'node:crypto'

function generateCertifiedFaces(certificate) {
  const {point_table: points, triangle_point_indices: triangles,
    pair_routes: routes, induced_cycles: cycles} = certificate
  const files = {}
  const padded = n => String(n).padStart(2, '0')
  const encode = vector => vector.reduce((code, x, i) => code + x * 8**i, 0)
  const literal = points.map(p => `(${encode(p)},${2*p.reduce((x,y)=>x+y,0)})`)
  const controls = [...new Set(triangles.flatMap(t => t.flatMap(i =>
    t.map(j => Math.min(i,j)*256 + Math.max(i,j)))))].sort((a,b)=>a-b)
  if (controls.length !== 1223) throw Error("Unexpected control census")
  const controlName = (i,j) => `p${Math.min(i,j)}_${Math.max(i,j)}`
  const atomCode = a => a === 'U' ? 'Atom.uniform' :
    Array.isArray(a) ? `(Atom.middle ${a[0]} ${a[1]})` : `(Atom.cycle ${a})`
  const atomKey = a => Array.isArray(a) ? a.join('_') : String(a)
  const fitKey = (atom, point) => `${atomKey(atom)}:${point}`
  const imports = names => names.map(n => `import ${n}`).join('\n')
  const pre = 'namespace VegaFaceHalves\nnoncomputable section\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n'
  const end = '\nend\nend VegaFaceHalves\n'
  const fits = new Map()
  function registerFit(atom, point) {
    const key = fitKey(atom, point)
    if (!fits.has(key)) fits.set(key, {id:fits.size, atom, point})
  }
  function corners(c, d, count, part) {
    if (count === 1) return ['U',c,d]
    return part === 0 ? ['U',c,[c,d]] : ['U',[c,d],d]
  }
  const diagonal = new Map()
  for (const [c,d,...indices] of routes) {
    indices.forEach((idx,j) => {
      const caps = corners(c,d,indices.length,j)
      triangles[idx].forEach((p,i) => registerFit(caps[i],p))
    })
    if (indices.length===1) {
      const [u,a,b] = triangles[indices[0]]
      if (!diagonal.has(c)) diagonal.set(c,[u,a,a])
      if (!diagonal.has(d)) diagonal.set(d,[u,b,b])
    }
  }
  if (fits.size!==450 || diagonal.size!==66) throw Error("Corner census")

  const blocks=[]
  for (let i=0;i<controls.length;i+=48) {
    const slice=controls.slice(i,i+48), n=padded(blocks.length)
    const pairs=slice.map(k=>[k>>8,k&255])
    const values=pairs.map(([a,b])=>`(${literal[a]},${literal[b]})`).join(',\n  ')
    const module='FaceHalfControls'+n
    files[module]=`prelude
import FaceHalfKernel

namespace VegaFaceHalves.B${n}
open VegaFaceHalves
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def controls : List Pair := [
  ${values}]

private theorem checked : controls.all checkPair = true := rfl

theorem every_control {e : Pair} (h : e∈controls) : checkPair e=true :=
  List.all_eq_true.mp checked e h

end
end VegaFaceHalves.B${n}
#print axioms VegaFaceHalves.B${n}.every_control
`
    blocks.push({module,n,pairs})
  }
  const names=[]
  for (let i=0;i<blocks.length;i+=4) {
    const group=blocks.slice(i,i+4), name='FaceHalfNames'+padded(names.length)
    let text=imports(group.map(b=>b.module))+'\n\n'+pre+'\n'
    for (const {n,pairs} of group) for (const [a,b] of pairs) {
      text+=`theorem ${controlName(a,b)} : checkPair (${literal[a]},${literal[b]})=true :=\n  B${n}.every_control (by decide +kernel)\n\n`
    }
    files[name]=text+end
    names.push(name)
  }
  const fitBlocks=[]
  const assignments=[...fits.values()]
  for (let i=0;i<assignments.length;i+=48) {
    const group=assignments.slice(i,i+48), name='FaceHalfFits'+padded(fitBlocks.length)
    let text='import FaceHalfBasis\n\n'+pre+'\n'
    for (const {id,atom,point} of group) {
      text+=`theorem f${id} : fits ${atomCode(atom)} ${literal[point]}=true := rfl\n`
    }
    files[name]=text+end+`#print axioms VegaFaceHalves.f${group.at(-1).id}\n`
    fitBlocks.push(name)
  }
  files.FaceHalfNamed=imports([...names,...fitBlocks])+'\n\n'+pre+
    `\ndef knownCycles : List Nat := [${cycles.join(',')}]\n`+end
  function checkedTriangle(caps, ps) {
    const fs = ps.map((p,i) => 'f'+fits.get(fitKey(caps[i],p)).id)
    const qs=[]
    for(let i=0;i<3;i++)for(let j=i;j<3;j++) {
      const a=ps[i],b=ps[j],e=controlName(a,b)
      qs.push(a<=b?e:`(reverse_pair ${e})`)
    }
    return '⟨'+[...ps.map(p=>literal[p]),...fs,...qs].join(',')+'⟩'
  }
  const rowBlocks=[]
  for(const [i,c] of cycles.entries()){
    const row=routes.filter(r=>r[0]===c)
    const entries=[]
    const diag=checkedTriangle(['U',c,c],diagonal.get(c))
    entries.push(`⟨${c},Face.direct ${diag}⟩`)
    for(const [,d,...indices] of row) {
      const simplices=indices.map((idx,j)=>checkedTriangle(corners(c,d,indices.length,j),triangles[idx]))
      const body=indices.length===1?'Face.direct '+simplices[0]:'Face.split '+simplices.join(' ')
      entries.push(`⟨${d},${body}⟩`)
    }
    const suffix=padded(i),module='FaceHalfRow'+suffix
    files[module]=`import FaceHalfNamed

namespace VegaFaceHalves.R${suffix}
open VegaFaceHalves
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 0

def faces : List (Sigma (fun d : Nat => Face ${c} d)) := [
  ${entries.join(',\n  ')}]

theorem rights : faces.map Sigma.fst = knownCycles.filter (fun d => Nat.ble ${c} d) := rfl

end
end VegaFaceHalves.R${suffix}
#print axioms VegaFaceHalves.R${suffix}.rights
`
    rowBlocks.push({module,suffix,c})
  }
  const simpler=rowBlocks.map(({suffix,c})=>`private theorem row_${suffix} : rowOK ${c}=true :=\n  decide_eq_true R${suffix}.rights`).join('\n')
  files.FaceHalfCoverage=imports(rowBlocks.map(x=>x.module))+'\n\n'+pre+
    `\ndef row : (c : Nat) → List (Sigma (fun d : Nat => Face c d))\n`+
    rowBlocks.map(({c,suffix})=>`  | ${c} => R${suffix}.faces`).join('\n')+
    `\n  | _ => []\n\nprivate def rowOK (c : Nat) : Bool :=\n  decide ((row c).map Sigma.fst = knownCycles.filter (fun d => Nat.ble c d))\n\n`+
    simpler+`\n\nprivate theorem all_rows : knownCycles.all rowOK=true := by\n  simp only [knownCycles,List.all_cons,List.all_nil,Bool.true_and,`+
    rowBlocks.map(x=>'row_'+x.suffix).join(',')+`]\n\ntheorem covers {c d : Nat} (hc : c∈knownCycles) (hd : d∈knownCycles) (order : c≤d) :\n    Nonempty (Face c d) := by\n  have pass := List.all_eq_true.mp all_rows c hc\n  have eq : (row c).map Sigma.fst = knownCycles.filter (fun k => Nat.ble c k) := of_decide_eq_true pass\n  have mem : d∈(row c).map Sigma.fst := by\n    rw [eq]\n    exact List.mem_filter.mpr ⟨hd,Nat.ble_eq_true_of_le order⟩\n  obtain ⟨item,_,hi⟩ := List.mem_map.mp mem\n  obtain ⟨k,witness⟩ := item\n  change k=d at hi\n  subst d\n  exact ⟨witness⟩\n`+end+
    `#print axioms VegaFaceHalves.covers\n`
  return files
}
const [dataPath, outputDir] = process.argv.slice(2)
if (!dataPath || !outputDir) throw Error('usage: node emit_face_proof.mjs face-half-selectors.json output-dir')
const source = readFileSync(dataPath)
if (createHash('sha256').update(source).digest('hex') !== '783a74b0c5716d8fc2a58385646c6f85c40edcfdeb05db3ff1ed71b95f3d1f2f') {
  throw Error('unexpected original triangle certificate')
}
const modules = generateCertifiedFaces(JSON.parse(source))
mkdirSync(outputDir, {recursive: true})
const manifest = {}
for (const [name, value] of Object.entries(modules)) {
  writeFileSync(join(outputDir, name+'.lean'), value)
  manifest[name] = {sha256: createHash('sha256').update(value).digest('hex'), bytes: Buffer.byteLength(value)}
}
writeFileSync(join(outputDir,'face-source-index.json'), JSON.stringify(manifest,null,2)+'\n')
