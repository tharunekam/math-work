module
public import EndpointTriangle
public import DyadicMass
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1191.EndpointScale
open Finset EndpointTriangle

noncomputable def count (b : ℕ → ℕ) (k : ℕ) := (markPrefix b (4^k)).card
noncomputable def aggregate (b : ℕ → ℕ) (k : ℕ) :=
  ∑ t ∈ range (k+1), (2:ℕ)^t * count b (k-t)

/-- One-step recurrence for the integer cumulative dyadic count. -/
theorem step (b : ℕ → ℕ) (k : ℕ) : aggregate b (k+1)=count b (k+1)+2*aggregate b k := by
  rw [aggregate,sum_range_succ']
  simp only [Nat.sub_zero,pow_zero,one_mul,Nat.succ_sub_succ_eq_sub,pow_succ]
  rw [add_comm]
  congr 1
  rw [aggregate,mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem inc (b : ℕ → ℕ) {x y : ℕ} (xy : x≤y) : markPrefix b x ⊆ markPrefix b y := by
  intro z hz
  obtain ⟨⟨zp,zx⟩,zm⟩ := in_prefix.mp hz
  exact in_prefix.mpr ⟨⟨zp,zx.trans xy⟩,zm⟩

/-- The square-root mean from H2 is charged to the actual integer dyadic
profile. Neither direction assumes a bound on the means or their counts. -/
theorem code_bounds (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (count b k-1)*aggregate b k ≤ 4*value b (4^k) ∧
    value b (4^k) ≤ count b (k+1)*aggregate b k := by
  classical
  let N := (4:ℕ)^k
  let E := markPrefix b N
  let W := ∑ x ∈ E, Nat.sqrt (N/x)
  have m := DyadicMass.mass_bounds E k (fun x hx => (in_prefix.mp hx).1.1)
  change W ≤ _ ∧ _ ≤ 2*W at m
  have filt (t : ℕ) : E.filter (fun x => x≤4^(k-t))=markPrefix b (4^(k-t)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨big,small⟩ := mem_filter.mp hx
      obtain ⟨⟨xp,_⟩,xm⟩ := in_prefix.mp big
      exact in_prefix.mpr ⟨⟨xp,small⟩,xm⟩
    · intro hx
      have le : (4:ℕ)^(k-t) ≤ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      exact mem_filter.mpr ⟨inc b le hx,(in_prefix.mp hx).1.2⟩
  simp only [filt] at m
  change W≤aggregate b k ∧ aggregate b k≤2*W at m
  have s := sandwich b h N
  change count b k*W ≤ W+2*value b N ∧ value b N ≤ (markPrefix b (2*N)).card*W at s
  have pred : (count b k-1)*W ≤ 2*value b N := by
    by_cases zero : count b k = 0
    · simp [zero]
    · have back : count b k=((count b k-1)+1) := by omega
      have mul : count b k*W=(count b k-1)*W+W := by
        conv_lhs => rw [back,Nat.add_mul,Nat.one_mul]
      omega
  have embed : (markPrefix b (2*N)).card ≤ count b (k+1) := by
    apply card_le_card (inc b ?_)
    dsimp [N]; rw [pow_succ]; omega
  constructor
  · calc
      (count b k-1)*aggregate b k ≤ (count b k-1)*(2*W) := Nat.mul_le_mul_left _ m.2
      _ = 2*((count b k-1)*W) := by ring
      _ ≤ 2*(2*value b N) := Nat.mul_le_mul_left _ pred
      _ = 4*value b (4^k) := by ring
  · exact s.2.trans (Nat.mul_le_mul embed m.1)

end Erdos1191.EndpointScale

#print axioms Erdos1191.EndpointScale.step
#print axioms Erdos1191.EndpointScale.code_bounds
