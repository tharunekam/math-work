import {mkdirSync,writeFileSync,readFileSync} from 'node:fs'
import {dirname,join} from 'node:path'
import {fileURLToPath} from 'node:url'
import {createHash} from 'node:crypto'

function regularCutSources(){
 const pre='namespace VegaRegularPacking.Census\nopen VegaC00Primitive VegaRegularPacking\nnoncomputable section\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\n'
 const end='\nend\nend VegaRegularPacking.Census\n'
 const kernel=`import RegularPentagonPacking
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

${pre}
def allowed (m : Nat) : Bool :=
  either (Nat.ble (cutValue m) 166) (cutMasks.any (fun k => Nat.beq k m))

def block : Nat → Nat → Bool
  | 0, base => allowed base
  | n+1, base => both (block n base) (block n (base+2^n))

theorem combine {a b : Bool} (ha : a = true) (hb : b = true) : both a b = true := by
  cases ha
  cases hb
  rfl

private theorem both_split {a b : Bool} (h : both a b=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all [both]

theorem block_at (n : Nat) : ∀ base m, block n base = true →
    base ≤ m → m < base + 2^n → allowed m = true := by
  induction n with
  | zero =>
    intro base m h hlo hhi
    have he : m = base := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
    subst m
    exact h
  | succ n ih =>
    intro base m h hlo hhi
    change both (block n base) (block n (base + 2^n)) = true at h
    obtain ⟨hl, hr⟩ := both_split h
    have hend : m < base + 2^n + 2^n := by
      simpa only [Nat.pow_succ, Nat.mul_two, Nat.add_assoc] using hhi
    by_cases hmid : m < base + 2^n
    · exact ih base m hl hlo hmid
    · exact ih (base + 2^n) m hr (Nat.le_of_not_lt hmid) hend
${end}
#print axioms VegaRegularPacking.Census.block_at
`
 const files={RegularCutCore:kernel},names=[]
 function combineRange(k,lo,stop){
   if(k===stop)return 'r'+k+'_'+lo
   return '(combine '+combineRange(k-1,lo,stop)+' '+combineRange(k-1,lo+2**(k-1),stop)+')'
 }
 for(let index=0;index<32;index++){
   const start=index*256,name='RegularCutPart'+String(index).padStart(2,'0');names.push(name)
   let s='import RegularCutCore\n\n'+pre+'\n'
   for(let j=0;j<256;j+=16)s+=`private theorem r4_${start+j} : block 4 ${start+j}=true := rfl\n`
   s+=`\ntheorem r8_${start} : block 8 ${start}=true := ${combineRange(8,start,4)}\n`+end+`#print axioms VegaRegularPacking.Census.r8_${start}\n`
   files[name]=s
 }
 files.RegularCutComplete=names.map(n=>'import '+n).join('\n')+'\n\n'+pre+`
theorem full : block 13 0 = true := ${combineRange(13,0,8)}

theorem bound_or_listed (m : Nat) (hm : m<8192) :
    cutValue m ≤ 166 ∨ m∈cutMasks := by
  have h := block_at 13 0 m full (Nat.zero_le m) hm
  cases v : Nat.ble (cutValue m) 166 with
  | true => exact Or.inl (Nat.le_of_ble_eq_true v)
  | false =>
    have good : cutMasks.any (fun k => Nat.beq k m) = true := by
      simpa only [allowed,v,either] using h
    obtain ⟨k,member,eq⟩ := List.any_eq_true.mp good
    exact Or.inr ((Nat.eq_of_beq_eq_true eq) ▸ member)

theorem extremal_iff (m : Nat) (hm : m<8192) :
    166 < cutValue m ↔ m∈cutMasks := by
  constructor
  · intro h
    rcases bound_or_listed m hm with small | member
    · exact False.elim ((Nat.not_lt_of_ge small) h)
    · exact member
  · intro member
    have e := Nat.eq_of_beq_eq_true (List.all_eq_true.mp extremal_values m member)
    simpa only [e] using (show 166 < 168 from by decide)

theorem maximum_cut_bound (m : Nat) (hm : m<8192) : cutValue m ≤ 168 := by
  rcases bound_or_listed m hm with small | member
  · exact Nat.le_trans small (by decide)
  · have e := Nat.eq_of_beq_eq_true (List.all_eq_true.mp extremal_values m member)
    rw [e] <;> exact Nat.le_refl _
`+end+['full','bound_or_listed','extremal_iff','maximum_cut_bound'].map(n=>'#print axioms VegaRegularPacking.Census.'+n).join('\n')+'\n'
 return files
}

const dir=process.argv[2],registry=JSON.parse(readFileSync(join(dirname(fileURLToPath(import.meta.url)),'cut-source-hashes.json'),'utf8'))
mkdirSync(dir,{recursive:true})
const files=regularCutSources()
if(Object.keys(files).length!==Object.keys(registry).length)throw Error('Source cardinality')
for(const [name,src] of Object.entries(files)){
 if(createHash('sha256').update(src).digest('hex')!==registry[name])throw Error(name)
 writeFileSync(join(dir,name+'.lean'),src)
}
