import AugmentedRelativeExact

/-! A physical column test for integral spanning trees in the complete lower
skeleton. The retained rows are exactly the ridges avoiding one actual
vertex. No Smith operation or change of simplex columns is permitted. -/
namespace W112.PhysicalSpanningRows

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m p : ℕ}

/-- The ordinary signed incidence on the original simplices, projected onto
all nonapex ridges. The assignment outside these ridges is immaterial. -/
def BasisAt (a : Fin m) (Y : Family m) (p : ℕ) : Prop :=
  ∀ f : Face m → ℤ, ∃! u : Face m → ℤ, IsChain Y (p+1) u ∧
    ∀ r : Face m, r.card=p+1 → a∉r → bd u r=f r

private theorem zero_bd (r : Face m) : bd (fun _ : Face m => (0:ℤ)) r=0 := by simp [bd]

private theorem same_cycle (a : Fin m) {c d : Face m → ℤ}
    (zc : ∀ r, bd c r=0) (zd : ∀ r, bd d r=0)
    (eq : ∀ r : Face m, a∉r → c r=d r) : c=d := by
  let z : Face m → ℤ := fun r => c r+(-1)*d r
  have off (r : Face m) (ha : a∉r) : z r=0 := by simp [z,eq r ha]
  have closed (r : Face m) : bd z r=0 := by
    change bd (fun t => c t+(-1)*d t) r=0
    rw [bd_add_mul,zc,zd]
    ring
  funext r
  by_cases ha : a∈r
  · have h := bd_apex_supported a z off (Finset.notMem_erase a r)
    rw [closed,Finset.insert_erase ha] at h
    have mul := congrArg (sgn r a * ·) h
    have hz : z r=0 := by simpa [←mul_assoc,sgn_square] using mul.symm
    change c r+(-1)*d r=0 at hz
    linarith
  · exact eq r ha

/-- Nonapex coordinates freely prescribe a cycle in the full lower skeleton. -/
theorem cycle_with_rows (a : Fin m) (f : Face m → ℤ) :
    ∃ z : Face m → ℤ, Grade (p+1) z ∧ (∀ r, bd z r=0) ∧
      ∀ r : Face m, r.card=p+1 → a∉r → z r=f r := by
  classical
  let v : Face m → ℤ := fun s => if a∈s ∧ s.card=p+2 then sgn s a * f (s.erase a) else 0
  have gv : Grade (p+2) v := by
    intro s nz
    by_contra h
    exact nz (by simp [v,h])
  have off (s : Face m) (h : a∉s) : v s=0 := by simp [v,h]
  refine ⟨bd v,W112.AugmentedRelativeExact.boundary_grade gv,bd_bd v,?_⟩
  intro r sz ha
  rw [bd_apex_supported a v off ha]
  simp [v,Finset.card_insert_of_notMem ha,sz,Finset.erase_insert ha,←mul_assoc,sgn_square]

private theorem boundary_rows_determine {Y : Family m} (a : Fin m) (cy : IsComplex Y)
    {u : Face m → ℤ} (cu : IsChain Y (p+1) u) {z : Face m → ℤ}
    (gz : Grade (p+1) z) (closed : ∀ r, bd z r=0)
    (rows : ∀ r : Face m, r.card=p+1 → a∉r → bd u r=z r) : bd u=z := by
  apply same_cycle a (bd_bd u) closed
  intro r hr
  by_cases sz : r.card=p+1
  · exact rows r sz hr
  · have zu : bd u r=0 := by by_contra h;exact sz ((boundary_is_chain cy cu r h).2)
    have zz : z r=0 := by by_contra h;exact sz (gz r h)
    exact zu.trans zz.symm

private theorem top_cycle_zero {Y : Family m} (cap : ∀ s∈Y,s.card≤p+2)
    (ay : Acyclic Y) {u : Face m → ℤ} (cu : IsChain Y (p+1) u)
    (closed : ∀ r, bd u r=0) : u=(fun _ => 0) := by
  obtain ⟨v,cv,fills⟩ := ay (p+1) u cu closed
  have vz : v=(fun _ => 0) := by
    funext s
    by_contra nz
    obtain ⟨hy,sz⟩ := cv s nz
    have hi := cap s hy
    omega
  funext s
  rw [←fills,vz,zero_bd]

theorem basisAt_of_acyclic {Y : Family m} (a : Fin m) (cy : IsComplex Y)
    (lower : ∀ r : Face m, r.card=p+1 → r∈Y) (cap : ∀ r∈Y,r.card≤p+2)
    (ay : Acyclic Y) : BasisAt a Y p := by
  intro f
  obtain ⟨z,gz,closed,rows⟩ := cycle_with_rows (p:=p) a f
  have cz : IsChain Y p z := fun r hr => ⟨lower r (gz r hr),gz r hr⟩
  obtain ⟨u,cu,hu⟩ := ay p z cz closed
  refine ⟨u,⟨cu,fun r sz hr => (hu r).trans (rows r sz hr)⟩,?_⟩
  rintro v ⟨cv,rv⟩
  have ev := boundary_rows_determine a cy cv gz closed
    (fun r sz hr => (rv r sz hr).trans (rows r sz hr).symm)
  let w : Face m → ℤ := fun r => v r+(-1)*u r
  have cw : IsChain Y (p+1) w := by
    intro r nz
    by_cases zv : v r=0
    · exact cu r (fun zu => nz (by simp [w,zv,zu]))
    · exact cv r zv
  have zw := top_cycle_zero cap ay cw (fun r => by
    change bd (fun t => v t+(-1)*u t) r=0
    rw [bd_add_mul,congrFun ev r,hu]
    ring)
  funext r
  have eq : v r+(-1)*u r=0 := congrFun zw r
  linarith

theorem acyclic_of_basisAt {Y : Family m} (a : Fin m) (cy : IsComplex Y)
    (lower : ∀ r : Face m, 0<r.card → r.card≤p+1 → r∈Y)
    (cap : ∀ r∈Y,r.card≤p+2) (b : BasisAt a Y p) : Acyclic Y := by
  intro q c cc closed
  by_cases low : q<p
  · have ambient : Acyclic (Finset.univ : Family m) :=
      acyclic_cone a (fun _ _ => Finset.mem_univ _)
    obtain ⟨u,cu,fill⟩ := ambient q c (fun r h => ⟨Finset.mem_univ _,(cc r h).2⟩) closed
    refine ⟨u,?_,fill⟩
    intro r h
    have sz := (cu r h).2
    exact ⟨lower r (by omega) (by omega),sz⟩
  by_cases mid : q=p
  · subst q
    obtain ⟨u,⟨cu,ru⟩,_⟩ := b c
    have eq := boundary_rows_determine a cy cu (fun r h => (cc r h).2) closed ru
    exact ⟨u,cu,congrFun eq⟩
  have c0 : c=(fun _ => 0) := by
    by_cases top : q=p+1
    · subst q
      obtain ⟨u,_,uniq⟩ := b (fun _ => 0)
      have ec := uniq c ⟨cc,fun r _ _ => closed r⟩
      have ez := uniq (fun _ => 0) ⟨fun _ nz => (nz rfl).elim,fun r _ _ => zero_bd r⟩
      exact ec.trans ez.symm
    · funext r
      by_contra nz
      obtain ⟨hy,sz⟩ := cc r nz
      have hi := cap r hy
      omega
  refine ⟨fun _ => 0,fun _ nz => (nz rfl).elim,?_⟩
  intro r
  rw [c0,zero_bd]

/-- A full-lower, dimension-bounded family is acyclic exactly when its
actual signed top columns form a basis on the prescribed physical rows. -/
theorem acyclic_iff_basisAt {Y : Family m} (a : Fin m) (cy : IsComplex Y)
    (lower : ∀ r : Face m, 0<r.card → r.card≤p+1 → r∈Y)
    (cap : ∀ r∈Y,r.card≤p+2) : Acyclic Y ↔ BasisAt a Y p :=
  ⟨basisAt_of_acyclic a cy (fun r h => lower r (by omega) (by omega)) cap,
    acyclic_of_basisAt a cy lower cap⟩

end W112.PhysicalSpanningRows
