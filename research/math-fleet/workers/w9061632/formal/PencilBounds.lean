import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

/-! Incidence lemmas for the six intersecting large lines of Erdős 19.
The lines in a pencil all contain its center. A line missing the center
crosses the pencil at as many distinct points as there are pencil lines. -/

namespace E19Pencil
open Finset

variable {V : Type*} [DecidableEq V]

theorem pencil_crossing (P : Finset (Finset V)) (b : Finset V) (v : V)
    (hv : ∀ e ∈ P, v ∈ e) (hbv : v ∉ b)
    (hlin : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1)
    (hmeet : ∀ e ∈ P, (b ∩ e).Nonempty) :
    P.card ≤ (b ∩ P.biUnion id).card := by
  classical
  let pick (e : Finset V) (he : e ∈ P) := Classical.choose (hmeet e he)
  have hp (e : Finset V) (he : e ∈ P) : pick e he ∈ b ∩ e :=
    Classical.choose_spec (hmeet e he)
  let fn : Finset V → V := fun e => if h : e ∈ P then pick e h else v
  apply Finset.card_le_card_of_injOn fn
  · intro e he
    have mem := Finset.mem_inter.mp (hp e he)
    simp only [fn, dif_pos he]
    exact Finset.mem_inter.mpr ⟨mem.1, Finset.mem_biUnion.mpr ⟨e, he, mem.2⟩⟩
  · intro e he f hf eq
    by_contra hne
    have ee : pick e he = pick f hf := by simpa only [fn, dif_pos he, dif_pos hf] using eq
    have xne : pick e he ≠ v := fun h => hbv (h ▸ (Finset.mem_inter.mp (hp e he)).1)
    have happy : ({pick e he, v} : Finset V) ⊆ e ∩ f := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hx | hz
      · subst w
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (hp e he)).2, by rw [ee]; exact (Finset.mem_inter.mp (hp f hf)).2⟩
      · have hz' := Finset.mem_singleton.mp hz
        subst w
        exact Finset.mem_inter.mpr ⟨hv e he, hv f hf⟩
    have lower := Finset.card_le_card happy
    rw [Finset.card_pair xne] at lower
    have upper := hlin e he f hf hne
    omega

theorem pencil_union (P : Finset (Finset V)) (v : V)
    (hv : ∀ e ∈ P, v ∈ e) :
    (P.biUnion id).card + P.card ≤ (∑ e ∈ P, e.card) + 1 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert e P he ih =>
    have hold : ∀ f ∈ P, v ∈ f := fun f hf => hv f (Finset.mem_insert_of_mem hf)
    have hone : v ∈ e := hv e (Finset.mem_insert_self ..)
    by_cases hP : P.Nonempty
    · obtain ⟨f, hf⟩ := hP
      have hu : v ∈ P.biUnion id := Finset.mem_biUnion.mpr ⟨f, hf, hold f hf⟩
      have hi : 1 ≤ (e ∩ P.biUnion id).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hone, hu⟩⟩
      have hu' := Finset.card_union_add_card_inter e (P.biUnion id)
      have prev := ih hold
      simp only [Finset.biUnion_insert, id_eq, Finset.card_insert_of_notMem he,
        Finset.sum_insert he]
      omega
    · have emp := Finset.not_nonempty_iff_eq_empty.mp hP
      subst P
      simp

theorem two_transversals_bound (P : Finset (Finset V)) (b c : Finset V) (v : V)
    (hv : ∀ e ∈ P, v ∈ e) (hbv : v ∉ b) (hcv : v ∉ c)
    (hlin : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1)
    (hb : ∀ e ∈ P, (b ∩ e).Nonempty) (hc : ∀ e ∈ P, (c ∩ e).Nonempty) :
    ((P.biUnion id ∪ b) ∪ c).card + 3 * P.card ≤
      (∑ e ∈ P, e.card) + b.card + c.card + 1 := by
  classical
  let U := P.biUnion id
  have h₀ := pencil_union P v hv
  have h₁ := pencil_crossing P b v hv hbv hlin hb
  have h₂ := pencil_crossing P c v hv hcv hlin hc
  have sub : c ∩ U ⊆ (U ∪ b) ∩ c := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hc, hu⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hu, hc⟩
  have h₃ := Finset.card_le_card sub
  have h₄ := Finset.card_union_add_card_inter b U
  have h₅ := Finset.card_union_add_card_inter (U ∪ b) c
  rw [Finset.union_comm b U] at h₄
  change U.card + P.card ≤ _ at h₀
  change P.card ≤ (b ∩ U).card at h₁
  change P.card ≤ (c ∩ U).card at h₂
  change ((U ∪ b) ∪ c).card + 3 * P.card ≤ _
  omega

theorem six_incidence_budget (t q b : Nat)
    (hcard : t + q + b = 6) (hbudget : 2*t + 5*q + 9*b ≤ 23) :
    3*t + 4*q + 5*b ≤ 21 := by omega

theorem no_low_multiplicity (a b c : Nat)
    (hsupport : a + b + c = 12) (hsize : a + 2*b + 3*c ≤ 21)
    (hpairs : b + 3*c = 15) : False := by omega

#print axioms pencil_crossing
#print axioms pencil_union
#print axioms two_transversals_bound
#print axioms six_incidence_budget
#print axioms no_low_multiplicity

end E19Pencil
