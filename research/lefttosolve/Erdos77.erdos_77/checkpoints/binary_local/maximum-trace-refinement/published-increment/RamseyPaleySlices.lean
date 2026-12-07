import RamseyPaleyC5

open SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators

namespace Erdos77PaleyLovasz

abbrev Letter := Fin 5 ⊕ Fin 2

def tag : Letter → Option (Fin 2)
  | .inl _ => none
  | .inr i => some i

def rim : Letter → Fin 5
  | .inl i => i
  | .inr _ => 0

def compatible : Letter → Letter → Prop
  | .inl i, .inl j => i = j ∨ (cycleGraph 5).Adj i j
  | .inr i, .inr j => i = j
  | _, _ => False

private theorem compatible_of {x y : Letter} (htags : tag x = tag y)
    (h : tag x = none → rim x = rim y ∨ (cycleGraph 5).Adj (rim x) (rim y)) :
    compatible x y := by
  cases x <;> cases y <;> simp_all [compatible, tag, rim]

abbrev Mask (s : ℕ) := Fin s → Option (Fin 2)
abbrev Active {s : ℕ} (p : Mask s) := {i : Fin s // p i = none}

def pattern {s : ℕ} (x : Fin s → Letter) : Mask s := fun i => tag (x i)

noncomputable def pack {s : ℕ} (p : Mask s) (x : Fin s → Letter) :
    Fin (Fintype.card (Active p)) → Fin 5 :=
  fun i => rim (x ((Fintype.equivFin (Active p)).symm i).val)

private theorem compatible_all {s : ℕ} {p : Mask s} {x y : Fin s → Letter}
    (hx : pattern x = p) (hy : pattern y = p)
    (hc : ∀ j, pack p x j = pack p y j ∨ (cycleGraph 5).Adj (pack p x j) (pack p y j)) :
    ∀ i, compatible (x i) (y i) := by
  intro i
  have hx' : tag (x i) = p i := congrFun hx i
  have hy' : tag (y i) = p i := congrFun hy i
  apply compatible_of (hx'.trans hy'.symm)
  intro hi
  have hp : p i = none := hx'.symm.trans hi
  simpa [pack] using hc (Fintype.equivFin (Active p) ⟨i,hp⟩)

def separated {s : ℕ} (S : Finset (Fin s → Letter)) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → ∃ i, ¬ compatible (x i) (y i)

private theorem slice_bound {s : ℕ} (S : Finset (Fin s → Letter)) (hS : separated S)
    (p : Mask s) :
    ((S.filter (fun x => pattern x = p)).card : ℝ) ≤ Real.sqrt 5 ^ Fintype.card (Active p) := by
  classical
  let T := S.filter (fun x => pattern x = p)
  have inj : Set.InjOn (pack p) (T : Set (Fin s → Letter)) := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨i, hi⟩ := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hn
    exact hi (compatible_all (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (fun j => Or.inl (congrFun hxy j)) i)
  have h : (strongPow (cycleGraph 5) (Fintype.card (Active p))).IsIndepSet
      (T.image (pack p) : Set (Fin (Fintype.card (Active p)) → Fin 5)) := by
    intro a ha b hb hab hadj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hne : x≠y := fun he => hab (congrArg (pack p) he)
    obtain ⟨i,hi⟩ := hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
    exact hi (compatible_all (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hadj.2 i)
  simpa only [Finset.card_image_of_injOn inj] using indepSet_card (T.image (pack p)) h

private def weight (p : Option (Fin 2)) : ℝ := if p = none then Real.sqrt 5 else 1

private theorem pattern_weight {s : ℕ} (p : Mask s) :
    Real.sqrt 5 ^ Fintype.card (Active p) = ∏ i, weight (p i) := by
  classical
  simp [weight, Active, Fintype.card_subtype, Finset.prod_ite]

theorem sum_pattern_weights (s : ℕ) :
    (∑ p : Mask s, Real.sqrt 5 ^ Fintype.card (Active p)) = (2+Real.sqrt 5)^s := by
  classical
  have hw : (∑ j : Option (Fin 2), weight j) = 2 + Real.sqrt 5 := by
    simp [Fintype.sum_option, weight, add_comm]
  calc
    _ = ∑ p : Mask s, ∏ i, weight (p i) :=
      Finset.sum_congr rfl (fun p _ => pattern_weight p)
    _ = (∑ j : Option (Fin 2), weight j)^s := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.sum_pow' (Finset.univ : Finset (Option (Fin 2))) weight s).symm
    _ = _ := by rw [hw]

theorem separated_card {s : ℕ} (S : Finset (Fin s → Letter)) (hS : separated S) :
    (S.card : ℝ) ≤ (2 + Real.sqrt 5)^s := by
  classical
  have hpart : (∑ p : Mask s, (S.filter (fun x => pattern x = p)).card) = S.card := by
    simpa using Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset (Mask s))) (s := S) (g := pattern)
      (fun _ _ => Finset.mem_univ _) (fun _ => (1:ℕ))
  rw [← sum_pattern_weights, ← hpart, Nat.cast_sum]
  exact Finset.sum_le_sum (fun p _ => slice_bound S hS p)

end Erdos77PaleyLovasz

#print axioms Erdos77PaleyLovasz.sum_pattern_weights
#print axioms Erdos77PaleyLovasz.separated_card
