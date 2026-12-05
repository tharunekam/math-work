import {readFileSync,writeFileSync,mkdirSync} from 'node:fs'
import {dirname,join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'

function emitThreePentagons(core,original,slices,save) {
 const {cycles,integer_points:points,splits}=core,N=cycles.length
 const pad=(n,k=3)=>String(n).padStart(k,'0')
 const imports=names=>names.map(k=>'import '+k).join('\n')
 const pre='namespace VegaThreePentagons\nopen VegaFaceHalves\nnoncomputable section\nset_option maxRecDepth 32000\nset_option maxHeartbeats 0\n'
 const end='\nend\nend VegaThreePentagons\n'
 const module=(name,imps,body,tr='')=>save(name,imports(imps)+'\n\n'+pre+'\n'+body+end+(tr?`#print axioms VegaThreePentagons.${tr}\n`:''))
 const keyP=x=>x.join(','),atomKey=a=>JSON.stringify(a),fk=(a,p)=>atomKey(a)+':'+p
 const atom=a=>a==='U'?'Atom.uniform':Array.isArray(a)?`(Atom.middle ${a[0]} ${a[1]})`:`(Atom.cycle ${a})`
 const point=p=>'v'+p
 const code=p=>p.reduce((s,x,i)=>s+x*8**i,0)
 const oldPoint=new Map(original.point_table.map((x,i)=>[keyP(x),i]))
 const oldPairs=new Set(original.triangle_point_indices.flatMap(t=>t.flatMap(i=>t.map(j=>Math.min(i,j)*1024+Math.max(i,j)))))
 const oldFits=new Map()
 for(const [a,b,...inds] of original.pair_routes) for(const [j,t] of inds.entries()){
   const cs=inds.length===1?['U',a,b]:j===0?['U',a,[a,b]]:['U',[a,b],b]
   original.triangle_point_indices[t].forEach((p,k)=>{const key=fk(cs[k],p);if(!oldFits.has(key))oldFits.set(key,'f'+oldFits.size)})
 }
 if(oldPairs.size!==1223||oldFits.size!==450)throw Error('Unrecognized two-pentagon dependency')
 const byTriple=new Map()
 const P=new Map(),F=new Map(),allP=new Set(),allF=new Set()
 let reusePairs=0,reuseFits=0
 const numericFits=[],numericPairs=[]
 const oldat=p=>oldPoint.get(keyP(points[p]))
 const id=(i,j,k)=>(i*66+j)*66+k
 function needFit(a,p){
   const key=fk(a,p);if(F.has(key))return
   const prior=oldFits.get(fk(a,oldat(p)))
   if(prior!==undefined){F.set(key,prior);reuseFits++}
   else{const name='g'+numericFits.length;numericFits.push({a,p,name});F.set(key,name)}
   allF.add(key)
 }
 function needPair(a,b){
   const i=Math.min(a,b),j=Math.max(a,b),key=i*1024+j;if(P.has(key))return
   const u=oldat(i),v=oldat(j),lo=Math.min(u,v),hi=Math.max(u,v)
   if(u!==undefined&&v!==undefined&&oldPairs.has(lo*1024+hi)){
     P.set(key,{proof:`p${lo}_${hi}`,flip:u>v});reusePairs++
   } else{
     const name=`q${i}_${j}`;P.set(key,{proof:name,flip:false});numericPairs.push({i,j,name})
   }
   allP.add(key)
 }
 function tetra(cs,ps){
   cs.forEach((a,k)=>needFit(a,ps[k]))
   for(let i=0;i<4;i++)for(let j=i;j<4;j++)needPair(ps[i],ps[j])
   return {cs,ps}
 }
 for(const chunk of slices)for(const [a,b,c,...ps] of chunk)
   byTriple.set(id(a,b,c),{tag:'direct',t:[tetra(['U',cycles[a],cycles[b],cycles[c]],ps)]})
 for(const [i,j,k,left,right] of splits){
   const [a,b,c]=[i,j,k].sort((u,v)=>u-v);const mid=[cycles[i],cycles[j]]
   const tag=i===a?(j===b?'splitAB':'splitAC'):'splitBC'
   byTriple.set(id(a,b,c),{tag,t:[tetra(['U',cycles[i],cycles[k],mid],left),tetra(['U',cycles[j],cycles[k],mid],right)]})
 }
 if(byTriple.size!==45760||allF.size!==1053||allP.size!==5678||reusePairs!==1062)throw Error('Unexpected certificate census')
 module('ThreePoints',['ThreeSimplexCore'],points.map((p,i)=>`abbrev ${point(i)} : Point := (${code(p)},${2*p.reduce((s,x)=>s+x,0)})`).join('\n')+'\n')
 const numerical=[]
 for(const [kind,items] of [['Controls',numericPairs],['Fits',numericFits]]){
   for(let first=0;first<items.length;first+=36){
     const group=items.slice(first,first+36),name='Three'+kind+pad(first/36)
     const decl=group.map(o=>kind==='Controls'?`theorem ${o.name} : checkPair (${point(o.i)},${point(o.j)})=true := rfl`:
        `theorem ${o.name} : fits ${atom(o.a)} ${point(o.p)}=true := rfl`).join('\n')
     module(name,['ThreePoints'],decl+'\n',group.at(-1).name);numerical.push(name)
   }
 }
 let base=`def Tail (a b : Nat) : Prop := ∀ c, c∈knownCycles → b<c → Nonempty (Cover a b c)\n\ndef Row (a : Nat) : Prop := ∀ b, b∈knownCycles → a<b → Tail a b\n\ntheorem tail_of_records (a b : Nat) (items : List (Sigma (fun k : Nat => Cover a b k)))\n    (eq : items.map Sigma.fst = knownCycles.filter (fun k => decide (b<k))) : Tail a b := by\n  intro c mem order\n  have h : c∈items.map Sigma.fst := by\n    rw [eq]\n    exact List.mem_filter.mpr ⟨mem,decide_eq_true order⟩\n  obtain ⟨item,_,he⟩ := List.mem_map.mp h\n  obtain ⟨k,witness⟩ := item\n  change k=c at he\n  subst c\n  exact ⟨witness⟩\n\ntheorem from_subtypes {P : Nat → Prop} (xs : List (Subtype P)) {k : Nat}\n    (mem : k∈xs.map Subtype.val) : P k := by\n  obtain ⟨v,_,he⟩ := List.mem_map.mp mem\n  exact he ▸ v.property\n\ntheorem row_of_tails (a : Nat) (xs : List (Subtype (Tail a)))\n    (eq : xs.map Subtype.val = knownCycles.filter (fun b => decide (a<b))) : Row a := by\n  intro b mem order\n  apply from_subtypes xs\n  rw [eq]\n  exact List.mem_filter.mpr ⟨mem,decide_eq_true order⟩\n`
 module('ThreeNamed',['FaceHalfNamed',...numerical],base,'tail_of_records')
 function render({cs,ps}){
   const terms=[...cs.map(atom),...ps.map(point),...cs.map((a,i)=>F.get(fk(a,ps[i])))]
   for(let i=0;i<4;i++)for(let j=i;j<4;j++){
      const a=ps[i],b=ps[j],h=P.get(Math.min(a,b)*1024+Math.max(a,b))
      terms.push((a>b)!==h.flip?`(reverse_pair ${h.proof})`:h.proof)
   }
   return '(@ofChecked '+terms.join(' ')+')'
 }
 const top=[]
 let batches=0
 for(let i=0;i<N;i++){
   const a=cycles[i],tails=[],localModules=[];let buf='',load=0
   function flush(){
     if(!buf)return
     const name='ThreeRows'+pad(batches++)
     module(name,['ThreeNamed'],buf);localModules.push(name);buf='';load=0
   }
   for(let j=i+1;j<N;j++){
     const b=cycles[j],terms=[]
     for(let k=j+1;k<N;k++){
       const e=byTriple.get(id(i,j,k));if(!e)throw Error('Missing triple')
       terms.push(`⟨${cycles[k]}, Cover.${e.tag} ${e.t.map(render).join(' ')}⟩`)
     }
     if(load+terms.length>144)flush()
     const key='data'+pad(i,2)+'_'+pad(j,2),proof='tail'+pad(i,2)+'_'+pad(j,2)
     buf+=`private def ${key} : List (Sigma (fun k : Nat => Cover ${a} ${b} k)) := [\n  ${terms.join(',\n  ')}]\n\ntheorem ${proof} : Tail ${a} ${b} :=\n  tail_of_records ${a} ${b} ${key} rfl\n\n`
     tails.push(`⟨${b},${proof}⟩`);load+=terms.length
   }
   flush()
   const key='items'+pad(i,2),proof='row'+pad(i,2),name='ThreeFirst'+pad(i,2)
   module(name,localModules.length?localModules:['ThreeNamed'],
     `private def ${key} : List (Subtype (Tail ${a})) := [${tails.join(',')}]\n\ntheorem ${proof} : Row ${a} := row_of_tails ${a} ${key} rfl\n`,proof)
   top.push({name,a,proof})
 }
 module('ThreeCoverage',top.map(o=>o.name),`private def rows : List (Subtype Row) := [${top.map(o=>`⟨${o.a},${o.proof}⟩`).join(',')}]\n\nprivate theorem keys : rows.map Subtype.val = knownCycles := rfl\n\ntheorem covers {a b c : Nat} (ha : a∈knownCycles) (hb : b∈knownCycles) (hc : c∈knownCycles)\n    (hab : a<b) (hbc : b<c) : Nonempty (Cover a b c) := by\n  have aa : a∈rows.map Subtype.val := keys.symm ▸ ha\n  exact (from_subtypes rows aa) b hb hab c hc hbc\n`,'covers')
 return {triple_count:byTriple.size,all_fit_count:F.size,reused_fit_count:reuseFits,new_fit_count:numericFits.length,all_control_count:P.size,reused_control_count:reusePairs,new_control_count:numericPairs.length,typed_row_blocks:batches}
}
const here=dirname(fileURLToPath(import.meta.url))
const [oldFaces,out]=process.argv.slice(2)
if(!oldFaces||!out)throw Error('Usage: node emit_three_pentagons.mjs face-half-selectors.json output-directory')
function hashed(path,expected){const s=readFileSync(path,'utf8');if(createHash('sha256').update(s).digest('hex')!==expected)throw Error(path);return JSON.parse(s)}
const reg=JSON.parse(readFileSync(join(here,'registry.json'),'utf8'))
const core=hashed(join(here,'corners-and-bisections.json'),reg.corner_certificate_sha256)
const previous=hashed(oldFaces,'783a74b0c5716d8fc2a58385646c6f85c40edcfdeb05db3ff1ed71b95f3d1f2f')
const slices=reg.direct_chunks.map(x=>hashed(join(here,x.file),x.sha256))
mkdirSync(out,{recursive:true})
const modules={}
const counts=emitThreePentagons(core,previous,slices,(name,body)=>{
  modules[name]={bytes:Buffer.byteLength(body),sha256:createHash('sha256').update(body).digest('hex')}
  writeFileSync(join(out,name+'.lean'),body)
})
const report={counts,modules}
const manifest=JSON.stringify(report,null,2)+'\n'
if(manifest!==readFileSync(join(here,'lean-source-index.json'),'utf8'))throw Error('Generated source index differs')
writeFileSync(join(out,'lean-source-index.json'),manifest)
