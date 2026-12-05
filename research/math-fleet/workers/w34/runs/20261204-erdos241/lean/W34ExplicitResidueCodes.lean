import W34ResidueUnionCodes
import W34SmallPerfect

/-! # Explicit cyclic address codes for up to four arbitrary residue classes -/

namespace W34ExplicitResidueCodes

open W34ResidueUnionCodes W34GroupSigned W34SmallPerfect W34B3 W34Maximum

theorem separates_of_zmod {u : ℕ} [NeZero u] {B : Finset (ZMod u)} {R : Finset ℕ}
    {g : ℕ → ZMod u} (hB : IsB3 B) (hg : Set.InjOn g (R : Set ℕ))
    (hmem : ∀ a ∈ R, g a ∈ B) : Separates R u 3 (fun a => (g a).val) := by
  classical
  intro p q hpc hqc hp hq hs
  have hsum (t : Multiset ℕ) :
      (((t.map (fun a => (g a).val)).sum : ℕ) : ZMod u) = (t.map g).sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
        ZMod.natCast_zmod_val, ih]
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ u).mpr hs
  rw [hsum,hsum] at hcast
  have hsupport (t : Multiset ℕ) (ht : ∀ a ∈ t, a ∈ R) :
      ∀ b ∈ t.map g, b ∈ B := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact hmem a (ht a ha)
  have hmap := hB (p.map g) (q.map g) (by simpa only [Multiset.card_map] using hpc)
    (by simpa only [Multiset.card_map] using hqc) (hsupport p hp) (hsupport q hq) hcast
  let f := Function.invFunOn g (R : Set ℕ)
  have hf : Set.LeftInvOn f g (R : Set ℕ) := hg.leftInvOn_invFunOn
  have hrec (t : Multiset ℕ) (ht : ∀ a ∈ t, a ∈ R) : (t.map g).map f = t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.map_cons, hf (ht a (Multiset.mem_cons_self a t)),
        ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))]
  calc
    p = (p.map g).map f := (hrec p hp).symm
    _ = (q.map g).map f := congrArg (Multiset.map f) hmap
    _ = q := hrec q hq

theorem filtered_card_le_of_cyclic_code {u : ℕ} [NeZero u]
    {B : Finset (ZMod u)} {A R : Finset ℕ} {N Q : ℕ} (hB : IsB3 B)
    (hcount : R.card ≤ B.card) (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A 3) :
    (A.filter (fun a => a%Q ∈ R)).card ≤ maxCard (u*(N/Q+1)) 3 := by
  classical
  obtain ⟨e⟩ : Nonempty (R ↪ B) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hcount)
  let g (r : ℕ) : ZMod u := if hr : r ∈ R then (e ⟨r,hr⟩ : ZMod u) else 0
  have hg (r : ℕ) (hr : r ∈ R) : g r = (e ⟨r,hr⟩ : ZMod u) := dif_pos hr
  have hmem (r : ℕ) (hr : r ∈ R) : g r ∈ B := by
    rw [hg r hr]
    exact (e ⟨r,hr⟩).property
  have hi : Set.InjOn g (R : Set ℕ) := by
    intro r hr s hs he
    rw [hg r hr,hg s hs] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  apply filtered_card_le_maxCard hI hA (Nat.pos_of_ne_zero (NeZero.ne u))
    (c := fun r => (g r).val) (fun r _ => (g r).val_lt)
  · intro r hr s hs he
    apply hi hr hs
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod u)) he
  · exact separates_of_zmod hB hi hmem

def threeCode : Finset (ZMod 13) := {0,1,4}
def fourCode : Finset (ZMod 30) := {0,1,5,19}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem three_code_verified : threeCode.card=3 ∧ IsB3 threeCode := by
  refine ⟨by decide, isB3_of_orderedCheck ?_⟩
  unfold orderedCheck
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem four_code_verified : fourCode.card=4 ∧ IsB3 fourCode := by
  refine ⟨by decide, isB3_of_orderedCheck ?_⟩
  unfold orderedCheck
  decide

theorem at_most_two_residues {A R : Finset ℕ} {N Q : ℕ}
    (hc : R.card ≤ 2) (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A 3) :
    (A.filter (fun a => a%Q ∈ R)).card ≤ maxCard (4*(N/Q+1)) 3 :=
  filtered_card_le_of_cyclic_code pair_perfect.2.1 (pair_perfect.1.symm ▸ hc) hI hA

theorem at_most_three_residues {A R : Finset ℕ} {N Q : ℕ}
    (hc : R.card ≤ 3) (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A 3) :
    (A.filter (fun a => a%Q ∈ R)).card ≤ maxCard (13*(N/Q+1)) 3 :=
  filtered_card_le_of_cyclic_code three_code_verified.2 (three_code_verified.1.symm ▸ hc) hI hA

theorem at_most_four_residues {A R : Finset ℕ} {N Q : ℕ}
    (hc : R.card ≤ 4) (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A 3) :
    (A.filter (fun a => a%Q ∈ R)).card ≤ maxCard (30*(N/Q+1)) 3 :=
  filtered_card_le_of_cyclic_code four_code_verified.2 (four_code_verified.1.symm ▸ hc) hI hA

end W34ExplicitResidueCodes
