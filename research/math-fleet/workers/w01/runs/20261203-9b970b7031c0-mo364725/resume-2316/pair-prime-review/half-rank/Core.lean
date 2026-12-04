import Geometry
import OrderCount

namespace W01MO364725.PairPrime.HalfRank
open scoped Classical

/-- The core bound for rationally independent columns. Every incident ridge has three
or more available extension vertices; one common vertex order hits sufficiently many ridges. -/
theorem core_bound {m : ℕ} (K : Type*) [Field K] (R S : Finset (Face m))
    (tri : ∀ r ∈ R, r.card = 3)
    (hi : LinearIndepOn ℚ (col ℚ R) (S : Set (Face m)))
    (hd : ∀ r : ↥R, (extensions r.val S).Nonempty → 3 ≤ (extensions r.val S).card) :
    S.card ≤ 2 * colRank K R S := by
  classical
  let A := {r : ↥R // (extensions r.val S).Nonempty}
  let hit (o : Equiv.Perm (Fin m)) (r : A) := Hit o r.val.val (extensions r.val.val S)
  have per (r : A) : Fintype.card (Equiv.Perm (Fin m)) ≤
      2 * (Finset.univ.filter fun o => hit o r).card := by
    have three := tri r.val.val r.val.property
    have ne : r.val.val.Nonempty := Finset.card_pos.mp (by omega)
    have bound := order_bound r.val.val (extensions r.val.val S) ne
      (extensions_disjoint _ _) (by rw [three]; exact hd r.val r.property)
    rw [Fintype.card_subtype] at bound
    exact bound
  obtain ⟨o,ho⟩ := order_with_many_hits hit per
  let H := {r : A // hit o r}
  have count : Fintype.card A ≤ 2 * Fintype.card H := by
    simpa only [H,Fintype.card_subtype] using ho
  let row (i : H) : ↥R := i.val.val
  let v (i : H) : Fin m := Classical.choose i.property
  have spec (i : H) : v i ∈ extensions (row i).val S ∧
      ∀ a ∈ (row i).val, o (v i) < o a := Classical.choose_spec i.property
  have inside (i : H) := (Finset.mem_filter.mp (spec i).1).2
  let pick (i : H) := insert (v i) (row i).val
  have cert := hit_independent K R o row v
    (fun _ _ h => Subtype.ext (Subtype.ext h))
    (fun i => (inside i).1) (fun i => (spec i).2)
  have rk := indep_count_le_rank K R S pick (fun i => (inside i).2) cert
  have hact : S.card ≤ Fintype.card A := active_card_bound R S hi
  exact hact.trans (count.trans (Nat.mul_le_mul_left 2 rk))

/-- Delete all incident columns at a ridge of degree one or two. Its restored pivot
increases field rank, while at most two columns have been deleted. -/
theorem independent_half_rank {m : ℕ} (K : Type*) [Field K] (R : Finset (Face m))
    (tri : ∀ r ∈ R, r.card = 3) (S : Finset (Face m))
    (hi : LinearIndepOn ℚ (col ℚ R) (S : Set (Face m))) :
    S.card ≤ 2 * colRank K R S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hd : ∀ r : ↥R, (extensions r.val S).Nonempty → 3 ≤ (extensions r.val S).card
    · exact core_bound K R S tri hi hd
    push_neg at hd
    obtain ⟨r,hr,hd⟩ := hd
    let E := extensions r.val S
    let B := E.image (fun u => insert u r.val)
    let U := S \ B
    have ext_spec {u} (hu : u ∈ E) : u ∉ r.val ∧ insert u r.val ∈ S :=
      (Finset.mem_filter.mp hu).2
    have bsub : B ⊆ S := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact (ext_spec hu).2
    obtain ⟨u,hu⟩ := hr
    let a := insert u r.val
    have ha : a ∈ S := (ext_spec hu).2
    have hab : a ∈ B := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have usub : U ⊆ S := Finset.sdiff_subset
    have hproper : U ⊂ S := ⟨usub, fun h => (Finset.mem_sdiff.mp (h ha)).2 hab⟩
    have prev := ih U hproper (hi.mono usub)
    have rk := peel_rank K R usub r a ha
      ((incidence_nonzero K _ _).2 ⟨u,(ext_spec hu).1,rfl⟩) (by
        intro b hb
        by_contra hn
        obtain ⟨v,hv,hb'⟩ := (incidence_nonzero K _ _).1 hn
        have hS := usub hb
        have he : v ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,hb' ▸ hS⟩
        exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_image.mpr ⟨v,he,hb'.symm⟩))
    have total : U.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card bsub
    have small : B.card ≤ (extensions r.val S).card := Finset.card_image_le
    omega

#print axioms core_bound
#print axioms independent_half_rank
end W01MO364725.PairPrime.HalfRank
