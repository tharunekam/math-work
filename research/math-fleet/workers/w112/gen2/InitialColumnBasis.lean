import InitialMarkedExact
import SelectFacets

/-! A single-stage certificate using an integral basis of the column lattice
in the initial marked chart. All rows and chambers are the registered faces. -/
namespace W112.InitialColumnBasis
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.InitialMarkedExact

variable {m p : ℕ}

private theorem bd_plus (f g : Face m → ℤ) (s : Face m) :
    bd (fun t => f t+g t) s=bd f s+bd g s := by
  simpa only [one_mul] using bd_add_mul f g 1 s

private theorem old_cone (v : Fin m) (f : Face m → ℤ) {s : Face m} (off : v∉s) :
    bd (cone v f) s=f s := by
  rw [bd_apex_supported v (cone v f) (fun t ht => by simp [cone,ht]) off]
  simp only [cone,Finset.mem_insert_self,ite_true,Finset.erase_insert off,←mul_assoc,sgn_square,one_mul]

/-- Physical chain homotopy for coning at the marked vertex. -/
theorem cone_contraction (v : Fin m) (f : Face m → ℤ) (s : Face m) :
    bd (cone v f) s+cone v (bd f) s=f s := by
  classical
  let e : Face m → ℤ := fun t => (bd (cone v f) t+cone v (bd f) t)+(-1)*f t
  have old (t : Face m) (off : v∉t) : e t=0 := by simp [e,old_cone v f off,cone,off]
  have closed (t : Face m) : bd e t=0 := by
    change bd (fun x => (bd (cone v f) x+cone v (bd f) x)+(-1)*f x) t=0
    rw [bd_add_mul,bd_plus,bd_bd,cone_boundary_of_cycle v (bd f) (bd_bd f)]
    ring
  have zero : e s=0 := by
    by_cases vs : v∈s
    · have h := bd_apex_supported v e old (Finset.notMem_erase v s)
      rw [closed,Finset.insert_erase vs] at h
      have solved := congrArg (sgn s v * ·) h
      simpa [←mul_assoc,sgn_square] using solved.symm
    · exact old s vs
  change (bd (cone v f) s+cone v (bd f) s)+(-1)*f s=0 at zero
  omega

/-- Literal signed column-lattice spanning and independence, allowing arbitrary
initial row deficiency. The domain J consists of actual old present n-faces. -/
def ChartBasis (X J : Family m) (v : Fin m) (p : ℕ) : Prop :=
  (∀ c : Face m → ℤ,IsChain X p c → (∀ T,v∈T → c T=0) →
    ∃ d : Face m → ℤ,IsChain J p d ∧
      ∀ r,v∉r → insert v r∉X → bd d r=bd c r) ∧
  (∀ d : Face m → ℤ,IsChain J p d →
    (∀ r,v∉r → insert v r∉X → bd d r=0) → ∀ T,d T=0)

def selected (X J : Family m) (v : Fin m) (p : ℕ) : Family m :=
  Finset.univ.filter (fun s => s.card=p+2 ∧ v∈s ∧ (s.erase v∉X ∨ s.erase v∈J))

private def offPart (v : Fin m) (c : Face m → ℤ) (t : Face m) : ℤ :=
  if v∈t then 0 else c t

private def presentPart (X : Family m) (v : Fin m) (c : Face m → ℤ) (t : Face m) : ℤ :=
  if t∈X then offPart v c t else 0

private def missingPart (X : Family m) (v : Fin m) (c : Face m → ℤ) (t : Face m) : ℤ :=
  if t∈X then 0 else offPart v c t

private theorem grade_cone {v : Fin m} {c : Face m → ℤ} (g : Grade (p+1) c)
    (s : Face m) (ne : cone v c s≠0) : s.card=p+2 := by
  have vs : v∈s := by by_contra off; exact ne (by simp [cone,off])
  have hit : c (s.erase v)≠0 := fun h => ne (by simp [cone,vs,h])
  have small := g _ hit
  rw [Finset.card_erase_of_mem vs] at small
  omega

theorem filling_at_mark {X J : Family m} (v : Fin m)
    (hj : ∀ T∈J,T∈X ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉X) (basis : ChartBasis X J v p)
    (z : Face m → ℤ) (gz : Grade (p+1) z) (closed : ∀ s,bd z s=0) :
    ∃ u : Face m → ℤ,IsChain (selected X J v p) (p+1) u ∧ ∀ s,s∉X → bd u s=z s := by
  classical
  let P := presentPart X v z
  let M := missingPart X v z
  let O := offPart v z
  have pchain : IsChain X p P := by
    intro t nt
    have mem : t∈X := by by_contra out; exact nt (by simp [P,presentPart,out])
    have nz : z t≠0 := fun zz => nt (by by_cases vt : v∈t <;> simp [P,presentPart,offPart,mem,vt,zz])
    exact ⟨mem,gz t nz⟩
  have noP (t : Face m) (vt : v∈t) : P t=0 := by simp [P,presentPart,offPart,vt]
  obtain ⟨d,hd,matchRows⟩ := basis.1 P pchain noP
  let w : Face m → ℤ := fun t => M t+d t
  have markFree (t : Face m) (vt : v∈t) : w t=0 := by
    have empty : d t=0 := by
      by_contra ne
      exact (hj t (hd t ne).1).2.1 vt
    simp [w,M,missingPart,offPart,vt,empty]
  have g (t : Face m) (nw : w t≠0) : t.card=p+1 := by
    by_cases nd : d t=0
    · have nz : z t≠0 := fun zz => nw (by by_cases vt : v∈t <;> by_cases tx : t∈X <;>
        simp [w,M,missingPart,offPart,tx,vt,zz,nd])
      exact gz t nz
    · exact (hd t nd).2
  have split : (fun t => M t+P t)=O := by
    funext t
    by_cases tx : t∈X <;> simp [M,P,O,missingPart,presentPart,tx]
  have oldCone : cone v O=cone v z := by
    funext t
    by_cases vt : v∈t <;> simp [cone,O,offPart,vt]
  refine ⟨cone v w,?_,?_⟩
  · intro s ns
    have vs : v∈s := by by_contra off; exact ns (by simp [cone,off])
    have size := grade_cone g s ns
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,vs,?_⟩,size⟩
    by_cases out : s.erase v∈X
    · right
      by_contra nj
      have zero : d (s.erase v)=0 := by by_contra ne; exact nj (hd _ ne).1
      exact ns (by simp [cone,vs,w,M,missingPart,out,zero])
    · exact Or.inl out
  · intro s sx
    by_cases vs : v∈s
    · have off := Finset.notMem_erase v s
      have missing : insert v (s.erase v)∉X := by rwa [Finset.insert_erase vs]
      have eq : bd w (s.erase v)=bd O (s.erase v) := by
        change bd (fun t => M t+d t) _=_
        rw [bd_plus,matchRows _ off missing,←bd_plus,split]
      have a := cone_contraction v w s
      have b := cone_contraction v O s
      have ow : O s=0 := by simp [O,offPart,vs]
      have oo : bd (cone v O) s=z s := by rw [oldCone,cone_boundary_of_cycle v z closed]
      rw [markFree s vs] at a
      rw [ow,oo] at b
      simp only [cone,if_pos vs,eq] at a b
      omega
    · have dz : d s=0 := by
        by_contra ne
        exact sx (hj _ (hd _ ne).1).1
      rw [old_cone v w vs]
      simp [w,M,missingPart,offPart,vs,sx,dz]

theorem injective_at_mark {X J : Family m} (v : Fin m) (basis : ChartBasis X J v p)
    {u : Face m → ℤ} (hu : IsChain (selected X J v p) (p+1) u)
    (zero : ∀ s,s∉X → bd u s=0) : ∀ s,u s=0 := by
  classical
  let f : Face m → ℤ := fun t => if v∈t then 0 else bd u t
  have apex (s : Face m) (off : v∉s) : u s=0 := by
    by_contra ne
    exact off (Finset.mem_filter.mp (hu s ne).1).2.2.1
  have recover : cone v f=u := by
    funext s
    by_cases vs : v∈s
    · have off := Finset.notMem_erase v s
      have eq := bd_apex_supported v u apex off
      rw [Finset.insert_erase vs] at eq
      simp [cone,vs,f,off,eq,←mul_assoc,sgn_square]
    · simp [cone,vs,apex s vs]
  have fromJ : IsChain J p f := by
    intro t nf
    have off : v∉t := by intro vt; exact nf (by simp [f,vt])
    have nu : bd u t≠0 := fun h => nf (by simp [f,off,h])
    have tx : t∈X := by by_contra out; exact nu (zero t out)
    have eq := bd_apex_supported v u apex off
    have hit : u (insert v t)≠0 := fun h => nu (by rw [eq,h,mul_zero])
    obtain ⟨mem,deg⟩ := hu _ hit
    have cases_ := (Finset.mem_filter.mp mem).2.2.2
    rw [Finset.erase_insert off] at cases_
    rw [Finset.card_insert_of_notMem off] at deg
    exact ⟨cases_.resolve_left (fun out => out tx),by omega⟩
  have closed (r : Face m) (off : v∉r) (missing : insert v r∉X) : bd f r=0 := by
    have h := cone_contraction v f (insert v r)
    rw [recover,zero _ missing] at h
    simp only [cone,Finset.mem_insert_self,ite_true,Finset.erase_insert off,zero_add,f,if_pos] at h
    have hs : sgn (insert v r) v≠0 := by
      intro he
      have sq := sgn_square (insert v r) v
      rw [he] at sq
      norm_num at sq
    exact (mul_eq_zero.mp h).resolve_left hs
  have allZero := basis.2 f fromJ closed
  intro s
  rw [←recover]
  simp [cone,allZero]

/-- A fixed marking vertex and actual column basis of the initial marked lattice
suffice directly for the full registered extension. There is no row-rank or
preceding-layer completeness assumption. -/
theorem registered_of_initial_columns {X J : Family m} (v : Fin m)
    (hX : IsComplex X) (dimX : HasDim X (p+1)) (acX : Acyclic X)
    (hj : ∀ T∈J,T∈X ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉X) (basis : ChartBasis X J v p) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  classical
  apply (W112.SelectFacets.extension_iff_selected_columns hX dimX acX).2
  refine ⟨selected X J v p,?_,?_⟩
  · intro s hs
    obtain ⟨ds,vs,cases_⟩ := (Finset.mem_filter.mp hs).2
    refine ⟨ds,?_⟩
    rcases cases_ with out | old
    · intro yes
      have positive : (s.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem vs,ds]; omega)
      exact out (hX.2 s yes _ positive (Finset.erase_subset _ _))
    · have fresh := (hj _ old).2.2.2
      rwa [Finset.insert_erase vs] at fresh
  · intro z gz cz
    obtain ⟨u,hu,fill⟩ := filling_at_mark v hj basis z gz cz
    refine ⟨u,⟨hu,fill⟩,?_⟩
    rintro w ⟨hw,wfill⟩
    let diff : Face m → ℤ := fun t => w t+(-1)*u t
    have chain : IsChain (selected X J v p) (p+1) diff := by
      intro t nt
      by_cases wz : w t=0
      · exact hu t (fun uz => nt (by simp [diff,wz,uz]))
      · exact hw t wz
    have oldzero (s : Face m) (out : s∉X) : bd diff s=0 := by
      change bd (fun t => w t+(-1)*u t) s=0
      rw [bd_add_mul,wfill s out,fill s out]
      ring
    funext t
    have eq := injective_at_mark v basis chain oldzero t
    change w t+(-1)*u t=0 at eq
    omega

#print axioms W112.InitialColumnBasis.cone_contraction
#print axioms W112.InitialColumnBasis.registered_of_initial_columns

end W112.InitialColumnBasis
