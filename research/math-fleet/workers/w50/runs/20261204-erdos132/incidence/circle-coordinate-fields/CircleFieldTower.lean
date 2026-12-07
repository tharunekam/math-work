import CircleFieldStep

namespace Erdos132.CircleFieldTower
open Finset CircleFieldStep
open scoped ComplexConjugate Classical

noncomputable def spectrum (A : Finset ℂ) := A.offDiag.image (fun u => value u.1 u.2)
noncomputable def known (A : Finset ℂ) (K : IntermediateField ℚ ℂ) :=
  (spectrum A).filter (fun z => z∈K)
noncomputable def core (B : Finset ℂ) (o : ℂ) := (B.erase o).image (value o)

private theorem stored (K : IntermediateField ℚ ℂ) {p x : ℂ} (pk:p∈K) (ck:conj p∈K)
    (xk:x∈K) (xu:‖x‖=1) : value p x∈K := by
  unfold value
  rw [DiamondPhysical.square p x xu]
  exact K.sub_mem (K.sub_mem (K.add_mem K.one_mem (K.mul_mem pk ck)) (K.div_mem pk xk)) (K.mul_mem ck xk)

private theorem positive_core (A B : Finset ℂ) (o:ℂ) (sub:B⊆A) (ho:o∈B)
    (K:IntermediateField ℚ ℂ) (bk:∀x∈B,x∈K) (unit:∀x∈B,‖x‖=1) :
    B.card-1 ≤ 2*(known A K).card := by
  classical
  have conjO : conj o=o⁻¹ := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,unit o ho]
    norm_num
  have onz : o≠0 := by
    rintro rfl
    have bad := unit 0 ho
    rw [norm_zero] at bad
    exact zero_ne_one bad
  have member : core B o⊆known A K := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨ne,xb⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(o,x),mem_offDiag.mpr ⟨sub ho,sub xb,ne.symm⟩,rfl⟩,?_⟩
    apply stored K (bk o ho) _ (bk x xb) (unit x xb)
    rw [conjO]
    exact K.inv_mem (bk o ho)
  have count : (B.erase o).card ≤ 2*(core B o).card := by
    calc
      _=∑d∈core B o,((B.erase o).filter (fun x => value o x=d)).card :=
        card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem (value o)
          (show x∈B.erase o from hx))
      _≤∑_∈core B o,2 := sum_le_sum (fun d _ =>
        row_two (B.erase o) o d onz (fun x hx => unit x (mem_erase.mp hx).2))
      _=_ := by simp [Nat.mul_comm]
  have smaller := card_le_card member
  have erase := card_erase_add_one ho
  omega

private theorem step_gain (A B : Finset ℂ) (sub:B⊆A) (p:ℂ) (pm:p∈A)
    (K L:IntermediateField ℚ ℂ) (inc:K≤L) (out:p∉K) (pk:p∈L) (pc:conj p∈L)
    (bk:∀x∈B,x∈K) (unit:∀x∈B,‖x‖=1) :
    (known A K).card+(fresh K B p).card≤(known A L).card := by
  classical
  have disj : Disjoint (known A K) (fresh K B p) := by
    apply disjoint_left.mpr
    intro d dk df
    obtain ⟨x,hx,rfl⟩ := mem_image.mp df
    exact (mem_filter.mp hx).2 (mem_filter.mp dk).2
  rw [←card_union_of_disjoint disj]
  apply card_le_card
  intro d hd
  rcases mem_union.mp hd with old|newVal
  · obtain ⟨realized,inside⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨realized,inc inside⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp newVal
    have xb := (mem_filter.mp hx).1
    have different : p≠x := fun eq => out (eq.symm ▸ bk x xb)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(p,x),mem_offDiag.mpr ⟨pm,sub xb,different⟩,rfl⟩,
      stored L pk pc (inc (bk x xb)) (unit x xb)⟩

/-- A tower of new observers consumes actual realized distance values
at every step, including steps algebraic over the earlier field. -/
theorem weighted (A B : Finset ℂ) (sub:B⊆A) (o:ℂ) (ho:o∈B) (unit:∀x∈B,‖x‖=1)
    (n:ℕ) (K:ℕ→IntermediateField ℚ ℂ) (p:ℕ→ℂ)
    (bk:∀i≤n,∀x∈B,x∈K i) (inc:∀i<n,K i≤K (i+1))
    (actual:∀i<n,p i∈A) (outside:∀i<n,p i∉K i)
    (point_mem:∀i<n,p i∈K (i+1)) (conj_mem:∀i<n,conj (p i)∈K (i+1)) :
    B.card-1+(B.card-2)*(∑i∈range n,weight (K i) (p i)) ≤ 2*(spectrum A).card := by
  classical
  have prefix_bound (t:ℕ) (bound:t≤n) :
      B.card-1+(B.card-2)*(∑i∈range t,weight (K i) (p i)) ≤ 2*(known A (K t)).card := by
    induction t with
    | zero =>
      simpa using positive_core A B o sub ho (K 0) (bk 0 (Nat.zero_le _)) unit
    | succ t ih =>
      have ok:t<n := by omega
      have prev := ih (by omega)
      have c := cost (K t) B (p t) (outside t ok) (bk t (by omega)) unit
      have grow := step_gain A B sub (p t) (actual t ok) (K t) (K (t+1)) (inc t ok)
        (outside t ok) (point_mem t ok) (conj_mem t ok) (bk t (by omega)) unit
      rw [Nat.mul_comm (weight (K t) (p t))] at c
      rw [sum_range_succ,Nat.mul_add]
      omega
  have cap := prefix_bound n le_rfl
  exact cap.trans (Nat.mul_le_mul_left 2 (card_le_card (filter_subset _ _)))

theorem actual_card (A : Finset ℂ) :
    (spectrum A).card=(A.offDiag.image (fun p => dist p.1 p.2)).card := by
  classical
  let T := A.offDiag.image (fun p => dist p.1 p.2)
  let f (d:ℝ) : ℂ := ((d^2:ℝ):ℂ)
  have inj : (↑T:Set ℝ).InjOn f := by
    intro x hx y hy eq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hy
    have same := Complex.ofReal_injective eq
    nlinarith only [same,dist_nonneg p.1 p.2,dist_nonneg q.1 q.2]
  have sets : T.image f=spectrum A := by
    dsimp [T,spectrum]
    rw [image_image]
    rfl
  rw [←sets,card_image_of_injOn inj]

end Erdos132.CircleFieldTower
#print axioms Erdos132.CircleFieldTower.weighted
#print axioms Erdos132.CircleFieldTower.actual_card
