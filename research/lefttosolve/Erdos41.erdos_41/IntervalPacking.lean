module

public import FormalConjectures.ErdosProblems.«41»

/-!
For a finite subset of a B₃ sequence, a signed sum x+y-z with z outside
the positive pair identifies both the pair (with repetitions) and z.
None of these values belongs to the original set. Counting inside the
smallest interval containing these signed sums gives a local packing bound.
-/

@[expose] public section

namespace Erdos41.IntervalPacking

private abbrev SignedPair (S : Finset ℕ) := Σ z : S, Sym (S.erase z.1) 2

private def positives {S : Finset ℕ} (q : SignedPair S) : Sym ℕ 2 :=
  q.2.map Subtype.val

private lemma positives_mem {S : Finset ℕ} (q : SignedPair S) {a : ℕ}
    (ha : a ∈ positives q) : a ≠ q.1.val ∧ a ∈ S := by
  obtain ⟨u, _, rfl⟩ := Sym.mem_map.mp ha
  exact Finset.mem_erase.mp u.property

private def value {S : Finset ℕ} (q : SignedPair S) : ℤ :=
  ((positives q).val.sum : ℤ) - q.1.val

private lemma value_injective {S : Finset ℕ} {A : Set ℕ}
    (hA : NtupleCondition A 3) (hS : ∀ x ∈ S, x ∈ A) :
    Function.Injective (@value S) := by
  rintro ⟨z, p⟩ ⟨w, q⟩ heq
  let P := positives (S := S) ⟨z,p⟩
  let Q := positives (S := S) ⟨w,q⟩
  have hp (a : ℕ) (ha : a ∈ P) := positives_mem (S := S) ⟨z,p⟩ ha
  have hq (a : ℕ) (ha : a ∈ Q) := positives_mem (S := S) ⟨w,q⟩ ha
  have hm : w.val ::ₘ P.val = z.val ::ₘ Q.val := by
    apply hA
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | h
      · exact hS _ w.property
      · exact hS _ (hp _ h).2
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | h
      · exact hS _ z.property
      · exact hS _ (hq _ h).2
    · simp
    · simp
    · change (P.val.sum : ℤ) - z.val = (Q.val.sum : ℤ) - w.val at heq
      simp only [Multiset.sum_cons]
      omega
  have hz : z.val ∈ w.val ::ₘ P.val := hm.symm ▸ Multiset.mem_cons_self _ _
  have hzw : z = w := Subtype.ext ((Multiset.mem_cons.mp hz).resolve_right
    (fun hzP => (hp _ hzP).1 rfl))
  subst w
  have hPQ := (Multiset.cons_inj_right z.val).mp hm
  have hpq : p = q := Sym.map_injective Subtype.val_injective 2 (Subtype.ext hPQ)
  cases hpq
  rfl

private lemma value_ne_member {S : Finset ℕ} {A : Set ℕ}
    (hA : NtupleCondition A 3) (hS : ∀ x ∈ S, x ∈ A)
    (q : SignedPair S) (a : S) : value q ≠ (a.val : ℤ) := by
  intro heq
  let P := positives q
  have hm : q.1.val ::ₘ P.val = q.1.val ::ₘ q.1.val ::ₘ {a.val} := by
    apply hA
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | h
      · exact hS _ q.1.property
      · exact hS _ (positives_mem q h).2
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hS _ (by first | exact q.1.property | exact a.property)
    · simp
    · simp
    · change (P.val.sum : ℤ) - q.1.val = a.val at heq
      simp only [Multiset.sum_cons, Multiset.sum_singleton]
      omega
  have hP := (Multiset.cons_inj_right q.1.val).mp hm
  have hz : q.1.val ∈ P.val := hP.symm ▸ Multiset.mem_cons_self _ _
  exact (positives_mem q hz).1 rfl

/-- All k singleton values and k·choose(k,2) reduced signed sums lie in an
interval of length 3H+1 when the original points lie in [L,L+H]. -/
theorem signed_interval_packing {A : Set ℕ} (hA : NtupleCondition A 3)
    (S : Finset ℕ) (L H : ℕ) (hS : ∀ x ∈ S, x ∈ A ∧ L ≤ x ∧ x ≤ L + H) :
    S.card + S.card * S.card.choose 2 ≤ 3 * H + 1 := by
  classical
  let T := Finset.Icc ((L : ℤ) - H) ((L : ℤ) + 2 * H)
  let f : S ⊕ SignedPair S → ℤ := Sum.elim (fun a => (a.val : ℤ)) value
  have hsubset (x : ℕ) (hx : x ∈ S) := (hS x hx).1
  have hf : Function.Injective f := by
    rintro (a | p) (b | q) h
    · have he : (a.val : ℤ) = b.val := h
      exact congrArg Sum.inl (Subtype.ext (Int.ofNat.inj he))
    · exact ((value_ne_member hA hsubset q a) h.symm).elim
    · exact ((value_ne_member hA hsubset p b) h).elim
    · exact congrArg Sum.inr (value_injective hA hsubset h)
  have hmaps : ∀ t, f t ∈ T := by
    rintro (a | q)
    · have ha := (hS a.val a.property).2
      change (a.val : ℤ) ∈ Finset.Icc ((L : ℤ) - H) ((L : ℤ) + 2 * H)
      exact Finset.mem_Icc.mpr (by omega)
    · have hq := (hS q.1.val q.1.property).2
      have hlo := Multiset.card_nsmul_le_sum (s := (positives q).val) (a := L)
        (fun a ha => (hS a (positives_mem q ha).2).2.1)
      have hhi := Multiset.sum_le_card_nsmul (positives q).val (L + H)
        (fun a ha => (hS a (positives_mem q ha).2).2.2)
      simp only [(positives q).property, smul_eq_mul] at hlo hhi
      change ((positives q).val.sum : ℤ) - q.1.val ∈
        Finset.Icc ((L : ℤ) - H) ((L : ℤ) + 2 * H)
      exact Finset.mem_Icc.mpr (by omega)
  have hc := Fintype.card_le_of_injective (fun t => (⟨f t, hmaps t⟩ : T))
    (fun _ _ he => hf (congrArg Subtype.val he))
  have hcount (z : S) : Fintype.card (Sym (S.erase z.val) 2) = S.card.choose 2 := by
    rw [Sym.card_sym_eq_choose, Fintype.card_coe, Finset.card_erase_of_mem z.property]
    have hz := Finset.card_pos.mpr ⟨z.val, z.property⟩
    congr 1
    omega
  simp only [SignedPair, Fintype.card_sum, Fintype.card_sigma, hcount, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hc
  dsimp [T] at hc
  rw [Int.card_Icc] at hc
  omega

/-- Any block of k+1 consecutive terms of a B₃ sequence satisfies this cubic
lower bound on its span. The start index and the position of the block are arbitrary. -/
theorem enumeration_span {f : ℕ → ℕ} (hf : StrictMono f)
    (hA : NtupleCondition (Set.range f) 3) (n k : ℕ) :
    (k + 1) + (k + 1) * (k + 1).choose 2 ≤ 3 * (f (n + k) - f n) + 1 := by
  let g (i : ℕ) := f (n + i)
  let S := (Finset.range (k + 1)).image g
  have hg : Function.Injective g := fun i j he => by
    have := hf.injective he
    omega
  have hcount : S.card = k + 1 := by simp [S, Finset.card_image_of_injective _ hg]
  have hm := hf.monotone (Nat.le_add_right n k)
  have hS (x : ℕ) (hx : x ∈ S) :
      x ∈ Set.range f ∧ f n ≤ x ∧ x ≤ f n + (f (n + k) - f n) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    refine ⟨⟨n + i, rfl⟩, hf.monotone (Nat.le_add_right n i), ?_⟩
    have hle : g i ≤ f (n + k) := hf.monotone (by omega : n + i ≤ n + k)
    omega
  simpa only [hcount] using signed_interval_packing hA S (f n) (f (n + k) - f n) hS

end Erdos41.IntervalPacking
