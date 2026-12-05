import RidgeTransport
import CoverAssembly

/-! Connected, nonempty exterior graphs provide both physical triangular
sections and integral avoidance fillings on the original vertices. -/
namespace W112.OrderedCover

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverProjection
open W112.ExteriorCut W112.RidgeTransport

variable {m n p : ℕ}

inductive PivotOrder {m : ℕ} : Family m → Prop
  | empty : PivotOrder ∅
  | insert {P : Family m} {r : Face m} : PivotOrder P → Joined P r →
      (∃ a, Allowed P r a) → PivotOrder (insert r P)

private theorem forget {R : Family m} (h : PivotOrder R) : Removable R := by
  induction h with
  | empty => exact .empty
  | insert _ joined _ ih => exact Removable.insert ih joined

private def atFace (F : Face m) (k : ℤ) (t : Face m) : ℤ := if F=t then k else 0

private theorem at_boundary (F : Face m) (k : ℤ) (s : Face m) :
    bd (atFace F k) s = k*bd (fun t => if F=t then 1 else 0) s := by
  unfold bd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases he : F=insert v s
  · simp [atFace,he,mul_comm]
  · simp [atFace,he]

private theorem bd_sum (u w : Face m → ℤ) (s : Face m) :
    bd (fun t => u t+w t) s = bd u s+bd w s := by
  simpa using bd_add_mul u w 1 s

private def Section (P U : Family m) : Prop :=
  ∀ z : Face m → ℤ, ∃! h : Face m → ℤ, Supported U h ∧ ∀ s ∈ P, bd h s=z s

private theorem insert_section {P U : Family m} {r : Face m} {a : Fin m}
    (allowed : Allowed P r a) (notOld : insert a r ∉ U) (sec : Section P U) :
    Section (insert r P) (insert (insert a r) U) := by
  classical
  let F := insert a r
  have independent (s : Face m) (hs : s ∈ P) (k : ℤ) : bd (atFace F k) s=0 := by
    rw [at_boundary]
    have z : bd (fun t : Face m => if F=t then 1 else 0) s=0 := by
      by_contra nz
      exact allowed.2 s hs (bd_unit_support nz).1
    rw [z,mul_zero]
  have diagonal (k : ℤ) : bd (atFace F k) r=k*sgn F a := by
    rw [at_boundary,bd_unit_insert r allowed.1]
  intro z
  obtain ⟨h,⟨sh,old⟩,only⟩ := sec z
  let k := sgn F a*(z r-bd h r)
  have value : k*sgn F a=z r-bd h r := by
    calc
      _ = (sgn F a*sgn F a)*(z r-bd h r) := by dsimp [k]; ring
      _ = _ := by rw [sgn_square,one_mul]
  refine ⟨fun t => h t+atFace F k t,⟨?_,?_⟩,?_⟩
  · intro t ht
    have out : t ∉ U := fun hu => ht (Finset.mem_insert_of_mem hu)
    have ne : F ≠ t := fun e => ht (e ▸ Finset.mem_insert_self _ _)
    simp [atFace,ne,sh t out]
  · intro s hs
    rcases Finset.mem_insert.mp hs with eq | prior
    · subst s
      rw [bd_sum,diagonal,value]
      omega
    · rw [bd_sum,independent s prior,add_zero,old s prior]
  · rintro u ⟨su,same⟩
    let b := mask U u
    have sb : Supported U b := fun t ht => by simp [b,mask,ht]
    have parts : u = fun t => b t+atFace F (u F) t := by
      funext t
      by_cases hF : F=t
      · subst t
        simp [b,mask,notOld,atFace,F]
      · by_cases ht : t ∈ U
        · simp [b,mask,ht,atFace,hF]
        · have u0 : u t=0 := su t (fun h => (Finset.mem_insert.mp h).elim (fun eq => hF eq.symm) ht)
          simp [b,mask,ht,atFace,hF,u0]
    have eb : b=h := by
      apply only b
      refine ⟨sb,?_⟩
      intro s hs
      have eq := same s (Finset.mem_insert_of_mem hs)
      conv at eq => lhs; rw [parts,bd_sum,independent s hs,add_zero]
      exact eq
    have eq := same r (Finset.mem_insert_self _ _)
    conv at eq => lhs; rw [parts,bd_sum,diagonal,eb]
    have coeff : u F*sgn F a = z r-bd h r := by omega
    have uk : u F=k := by
      change u F = sgn F a*(z r-bd h r)
      rw [←coeff]
      calc
        _ = u F*(sgn F a*sgn F a) := by rw [sgn_square,mul_one]
        _ = _ := by ring
    rw [parts,eb,uk]

private theorem section_of_order {X R : Family m} (order : PivotOrder R)
    (degree : ∀ r ∈ R, r.card=n) (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X) :
    ∃ U : Family m, (∀ t ∈ U, t.card=n+1 ∧ t ∉ X ∧ ∃ r ∈ R, r ⊆ t) ∧ Section R U := by
  classical
  induction order with
  | empty =>
    refine ⟨∅,by simp,?_⟩
    intro _
    refine ⟨fun _ => 0,⟨fun _ _ => rfl,by simp⟩,?_⟩
    rintro u ⟨su,_⟩
    funext t
    exact su t (Finset.notMem_empty _)
  | @insert P r prior _ chooseA ih =>
    obtain ⟨U,tops,sec⟩ := ih (fun s hs => degree s (Finset.mem_insert_of_mem hs))
      (fun s hs => unused s (Finset.mem_insert_of_mem hs))
    obtain ⟨a,ha⟩ := chooseA
    let F := insert a r
    have absent : F ∉ U := by
      intro hf
      obtain ⟨s,hs,sub⟩ := (tops _ hf).2.2
      exact ha.2 s hs sub
    refine ⟨insert F U,?_,insert_section ha absent sec⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with eq | prev
    · subst t
      have rr := Finset.mem_insert_self r P
      exact ⟨by change (insert a r).card=n+1; rw [Finset.card_insert_of_notMem ha.1,degree r rr],
        unused r rr a ha.1,r,rr,Finset.subset_insert _ _⟩
    · obtain ⟨sz,nx,s,hs,sub⟩ := tops t prev
      exact ⟨sz,nx,s,Finset.mem_insert_of_mem hs,sub⟩

/-- Any cover order having a nonempty connected exterior graph at every step is
sufficient, without a cardinality bound or a global apex. -/
theorem extend_of_pivot_order {X R : Family m} (hX : IsComplex X)
    (hd : HasDim X (p+2)) (ac : Acyclic X) (a : Fin m) (order : PivotOrder R)
    (degree : ∀ r ∈ R, r.card=p+2) (unused : ∀ r ∈ R, ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    (cover : Covered X R (p+2)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+2) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+2 → s ∈ Y := by
  classical
  obtain ⟨U,tops,sec⟩ := section_of_order order degree unused
  apply W112.CoverAssembly.extend_of_cover_sections hX hd ac unused cover sec tops
  intro z gz closed zero
  obtain ⟨f,gf,af,fill⟩ := fill_avoiding_of_removable a (forget order) degree z gz closed zero
  refine ⟨f,?_,fill⟩
  intro t ht
  by_contra nz
  apply ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,gf t nz,fun r hr sub => nz (af t ⟨r,hr,sub⟩)⟩

end W112.OrderedCover
