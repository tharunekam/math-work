import W51CombMatrixCase00
import W51CombMatrixCase01
import W51CombMatrixCase02
import W51CombMatrixCase03
import W51CombMatrixCase04
import W51CombMatrixCase05
import W51CombMatrixCase06
import W51CombMatrixCase07
import W51CombMatrixCase08
import W51CombMatrixCase09
import W51CombMatrixCase10
import W51CombMatrixCase11
import W51CombMatrixCase12
import W51CombMatrixCase13
import W51CombMatrixCase14
import W51CombMatrixCase15
import W51CombMatrixCase16
import W51CombMatrixCase17

namespace W51.CombMatrix
open W51.CanonicalComb W51.Rule30Line

theorem checked_offsets (e : Nat) (h : e<18) : SoundCase e (build e) := by
  by_cases eq0 : e=0
  · simpa only [eq0] using case0
  by_cases eq1 : e=1
  · simpa only [eq1] using case1
  by_cases eq2 : e=2
  · simpa only [eq2] using case2
  by_cases eq3 : e=3
  · simpa only [eq3] using case3
  by_cases eq4 : e=4
  · simpa only [eq4] using case4
  by_cases eq5 : e=5
  · simpa only [eq5] using case5
  by_cases eq6 : e=6
  · simpa only [eq6] using case6
  by_cases eq7 : e=7
  · simpa only [eq7] using case7
  by_cases eq8 : e=8
  · simpa only [eq8] using case8
  by_cases eq9 : e=9
  · simpa only [eq9] using case9
  by_cases eq10 : e=10
  · simpa only [eq10] using case10
  by_cases eq11 : e=11
  · simpa only [eq11] using case11
  by_cases eq12 : e=12
  · simpa only [eq12] using case12
  by_cases eq13 : e=13
  · simpa only [eq13] using case13
  by_cases eq14 : e=14
  · simpa only [eq14] using case14
  by_cases eq15 : e=15
  · simpa only [eq15] using case15
  by_cases eq16 : e=16
  · simpa only [eq16] using case16
  by_cases eq17 : e=17
  · simpa only [eq17] using case17
  omega

/-- The initial western row is arbitrary beyond the sparse block. -/
theorem bounded_witness (q : Nat) (u : Nat → Nat → Bool) (hu : Law u) (nearby : OneBlock (u 0) q 44) :
    ∃ t≤7*q+43,Hit u t := local_upper build checked_offsets q u hu nearby

theorem actual_sharp11 :
    FirstHit (western (plus 314090 11)) (7*314090+43) := by
  apply exact_lower (build 11) 11 314090 case11 (by decide) sharp11
  exact bounded_witness 314090 _ (western_law _) (plus_block _ _ _)

theorem actual_sharp12 :
    FirstHit (western (plus 235594 12)) (7*235594+43) := by
  apply exact_lower (build 12) 12 235594 case12 (by decide) sharp12
  exact bounded_witness 235594 _ (western_law _) (plus_block _ _ _)

theorem minimal_deadline (a : Nat) :
    (∀ q (u : Nat → Nat → Bool), Law u → OneBlock (u 0) q 44 → ∃ t≤7*q+a,Hit u t) ↔ 43≤a := by
  constructor
  · intro all
    obtain ⟨t,ht,hit⟩ := all 314090 (western (plus 314090 11)) (western_law _) (plus_block _ _ _)
    by_cases good : 43≤a
    · exact good
    · exact False.elim (actual_sharp11.2 t (by omega) hit)
  · intro large q u hu nearby
    obtain ⟨t,ht,hit⟩ := bounded_witness q u hu nearby
    exact ⟨t,by omega,hit⟩

theorem minimal_sparse_width (width : Nat) :
    (∀ q (u : Nat → Nat → Bool), Law u → OneBlock (u 0) q width → ∃ t≤7*q+43,Hit u t) ↔ 44≤width := by
  constructor
  · intro all
    by_cases long : 44≤width
    · exact long
    · obtain ⟨u,hu,nearby,miss⟩ := impossibility_shorter_width 314090 11 actual_sharp11 width (by omega)
      obtain ⟨t,ht,hit⟩ := all 314090 u hu nearby
      exact False.elim (miss t ht hit)
  · rintro long q u hu ⟨prefix,e,tail⟩
    exact bounded_witness q u hu ⟨prefix,e,fun j hj => tail j (by omega)⟩

/-- Canonical Hee-San R2.H2 equations with the explicit sparse-block initial hypothesis. -/
theorem canonical_sparse (q : Nat) (w : Nat → Bool) (X : Nat → Nat → Bool)
    (driver : ∀ t, w t=clock t)
    (prefix : ∀ j<7*q,X 0 j=seed q j)
    (one : ∀ i<44, ∀ j<44, X 0 (7*q+i)=true → X 0 (7*q+j)=true → i=j)
    (edge : ∀ t,X (t+1) 0=xor (X t 1) (X t 0 || w t))
    (inside : ∀ t j,X (t+1) (j+1)=xor (X t (j+2)) (X t (j+1) || X t j)) :
    ∃ t≤7*q+43,w t=true ∧ X t 0=w (t+1) := by
  have convert (a b c : Bool) : xor a (b || c)=rule a b c := by
    cases a <;> cases b <;> cases c <;> rfl
  have law : Law X := by
    constructor
    · intro t
      rw [edge,driver,convert]
    · intro t j
      rw [inside,convert]
  obtain ⟨t,ht,hit⟩ := bounded_witness q X law ((one_block_iff _ _ _).mpr ⟨prefix,one⟩)
  exact ⟨t,ht,by simpa only [driver] using hit⟩

#print axioms bounded_witness
#print axioms actual_sharp11
#print axioms actual_sharp12
#print axioms minimal_deadline
#print axioms minimal_sparse_width
#print axioms canonical_sparse
end W51.CombMatrix
