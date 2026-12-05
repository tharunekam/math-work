prelude
import PairMomentGap
import FibreEnumeration

namespace A401119.FibreMomentCriterion

/-- Actual, unscaled output multiplicities satisfy the third-moment identity
precisely when none exceed four, provided each multiplicity is even. -/
theorem actual_counts (ms : List Nat) (h : ∀ m ∈ ms, ∃ k, m = 2*k) :
    (ms.map (fun m => m^3)).sum + 8*ms.sum =
      6*(ms.map (fun m => m^2)).sum ↔ ∀ m ∈ ms, m ≤ 4 := by
  have witness (l : List Nat) (he : ∀ m ∈ l, ∃ k, m = 2*k) :
      ∃ ks : List Nat, l = ks.map (fun k : Nat => 2*k) := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨k,hk⟩ := he x (by simp)
      obtain ⟨ks,hks⟩ := ih (fun m hm => he m (by simp [hm]))
      exact ⟨k::ks, by simp [hk,hks]⟩
  obtain ⟨p,rfl⟩ := witness ms h
  have he := PairMomentGap.eq_iff p
  simp only [List.map_map, List.forall_mem_map, Function.comp_def]
  change PairMomentGap.cube p + 8*PairMomentGap.mass p = 6*PairMomentGap.square p ↔ _
  rw [he]
  constructor <;> intro bound k hk <;> have := bound k hk <;> omega

theorem total_mass {α β : Type} [DecidableEq β] (points : List α)
    (bins : List β) (complete : ∀ y, y ∈ bins) (unique : bins.Nodup) (f : α → β) :
    (bins.map (fun b => points.countP fun x => decide (f x = b))).sum = points.length := by
  have incr (x : α) (xs : List α) (ys : List β) :
      (ys.map (fun b => (x::xs).countP fun z => decide (f z = b))).sum =
        (ys.map (fun b => xs.countP fun z => decide (f z = b))).sum + ys.count (f x) := by
    induction ys with
    | nil => rfl
    | cons b ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hb : f x = b
      · subst b
        simp <;> omega
      · have hb' : b ≠ f x := Ne.symm hb
        simp [hb, hb'] <;> omega
  induction points with
  | nil =>
    clear complete unique
    induction bins with
    | nil => rfl
    | cons x xs ih =>
      simpa only [List.map_cons,List.sum_cons,List.countP_nil,Nat.zero_add] using ih
  | cons x xs ih =>
    rw [incr, ih]
    have h1 : bins.count (f x) = 1 := by simpa [complete] using unique.count (a := f x)
    simp [h1]

/-- Fibre-moment criterion for an explicitly enumerated binary translation.
For the normalized power derivative one sets turn(x)=x+1 and f(x)=x^d. -/
theorem derivative (α β : Type) [DecidableEq β] (points : List α) (outputs : List β)
    (all_points : ∀ x, x ∈ points) (all_outputs : ∀ b, b ∈ outputs)
    (output_unique : outputs.Nodup)
    (unique : points.Nodup) (turn : α → α) (involutive : ∀ x, turn (turn x) = x)
    (free : ∀ x, turn x ≠ x) (rank : α → Nat)
    (rank_inj : ∀ {x y}, rank x = rank y → x = y)
    (f : α → β) (combine : β → β → β) (symm : ∀ x y, combine x y = combine y x) :
    let m := fun b => points.countP (fun x => decide (combine (f (turn x)) (f x) = b))
    let ms := outputs.map m
    (ms.map (fun z => z^3)).sum + 8*points.length = 6*(ms.map (fun z => z^2)).sum ↔
      ∀ b, m b ≤ 4 := by
  dsimp only
  rw [←total_mass points outputs all_outputs output_unique (fun x => combine (f (turn x)) (f x))]
  rw [actual_counts]
  · simp [all_outputs]
  · intro m hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    exact FibreEnumeration.even_derivative points all_points unique turn involutive free
      rank rank_inj f combine symm b

end A401119.FibreMomentCriterion

#print axioms A401119.FibreMomentCriterion.actual_counts
#print axioms A401119.FibreMomentCriterion.total_mass
#print axioms A401119.FibreMomentCriterion.derivative
