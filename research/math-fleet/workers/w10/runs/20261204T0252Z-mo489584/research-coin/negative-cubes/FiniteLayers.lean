import Mathlib

namespace OMA.CoinCube489584

/-- Each state records the current amount and the set of labels adjoined since
its initial amount. Counting distinct states can only reduce the path count. -/
def pathLayer (initial : Finset ℕ) (next : ℕ → Finset ℕ) : ℕ → Finset (ℕ × Finset ℕ)
  | 0 => initial.image (fun x => (x, ∅))
  | m+1 => (pathLayer initial next m).biUnion fun v =>
      (next v.1).image fun s => (v.1+s, insert s v.2)

private theorem card_union_step_le {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → Finset β) (L : ℕ) (h : ∀ a, (f a).card ≤ L) :
    (A.biUnion f).card ≤ A.card * L := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    calc
      ((insert a A).biUnion f).card = (f a ∪ A.biUnion f).card := by rw [Finset.biUnion_insert]
      _ ≤ (f a).card + (A.biUnion f).card := Finset.card_union_le _ _
      _ ≤ (insert a A).card * L := by
        rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]
        have := h a
        omega

/-- An upper bound for the number of allowed labels at every reached amount
bounds the number of states of each length. -/
theorem card_pathLayer_le (initial : Finset ℕ) (next : ℕ → Finset ℕ)
    (L : ℕ) (h : ∀ n, (next n).card ≤ L) (m : ℕ) :
    (pathLayer initial next m).card ≤ initial.card * L^m := by
  induction m with
  | zero => simpa [pathLayer] using
      (Finset.card_image_le (s := initial) (f := fun n => (n, (∅ : Finset ℕ))))
  | succ m ih =>
    have hstep (v : ℕ × Finset ℕ) :
        ((next v.1).image (fun s => (v.1+s, insert s v.2))).card ≤ L :=
      Finset.card_image_le.trans (h v.1)
    calc
      (pathLayer initial next (m+1)).card ≤ (pathLayer initial next m).card * L :=
        card_union_step_le _ _ _ hstep
      _ ≤ (initial.card * L^m) * L := Nat.mul_le_mul_right L ih
      _ = initial.card * L^(m+1) := by rw [pow_succ, Nat.mul_assoc]

/-- A removable other label at every proper protected subface puts the full
coordinate deletion into the counted layer at the cube's exact top. -/
theorem protected_shadow_mem_pathLayer (initial : Finset ℕ) (next : ℕ → Finset ℕ)
    (value : Finset ℕ → ℕ) (E : Finset ℕ) (i : ℕ) (hi : i ∈ E)
    (hroot : value {i} ∈ initial)
    (hstep : ∀ J ⊆ E, i ∈ J → (J.erase i).Nonempty →
      ∃ s ∈ J.erase i, s ∈ next (value (J.erase s)) ∧ value J = value (J.erase s)+s) :
    (value E, E.erase i) ∈ pathLayer initial next (E.card-1) := by
  classical
  suffices h : ∀ m : ℕ, ∀ J : Finset ℕ, J.card = m → J ⊆ E → i ∈ J →
      (value J, J.erase i) ∈ pathLayer initial next (J.card-1) by
    exact h E.card E rfl (fun _ hs => hs) hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hm hJ hj
    by_cases hn : (J.erase i).Nonempty
    · obtain ⟨s, hs, hnext, hvalue⟩ := hstep J hJ hj hn
      obtain ⟨hsi, hsJ⟩ := Finset.mem_erase.mp hs
      have hi' : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hsi, hj⟩
      have hc := Finset.card_erase_of_mem hsJ
      have hpos := Finset.card_pos.mpr (show (J.erase s).Nonempty from ⟨i,hi'⟩)
      have hrec := ih (J.erase s).card (by omega) (J.erase s) rfl
        ((Finset.erase_subset _ _).trans hJ) hi'
      have hindex : J.card-1 = ((J.erase s).card-1)+1 := by omega
      rw [hindex, pathLayer]
      apply Finset.mem_biUnion.mpr
      refine ⟨(value (J.erase s), (J.erase s).erase i), hrec, Finset.mem_image.mpr ?_⟩
      refine ⟨s, hnext, ?_⟩
      change (value (J.erase s)+s, insert s ((J.erase s).erase i)) = (value J, J.erase i)
      have heq : (J.erase s).erase i = (J.erase i).erase s := Finset.erase_right_comm
      rw [← hvalue, heq, Finset.insert_erase hs]
    · have heq : J = {i} := by
        apply Finset.ext
        intro s
        constructor
        · intro hs
          by_contra hsi
          have hneq : s ≠ i := fun he => hsi (by simp [he])
          exact hn ⟨s, Finset.mem_erase.mpr ⟨hneq, hs⟩⟩
        · intro hs
          have he : s = i := Finset.mem_singleton.mp hs
          simpa only [he] using hj
      rw [heq]
      simpa [pathLayer, Finset.mem_image] using hroot

end OMA.CoinCube489584

#check OMA.CoinCube489584.card_pathLayer_le
#print axioms OMA.CoinCube489584.card_pathLayer_le
#check OMA.CoinCube489584.protected_shadow_mem_pathLayer
#print axioms OMA.CoinCube489584.protected_shadow_mem_pathLayer
