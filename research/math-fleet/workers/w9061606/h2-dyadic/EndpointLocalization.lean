module
public import EndpointTriangle

@[expose] public section

namespace Erdos1191.EndpointTriangle

open Finset

private theorem prefix_mono (b : ℕ → ℕ) : Monotone (markPrefix b) := by
  intro x y xy v hv
  obtain ⟨⟨vp,vx⟩,vm⟩ := in_prefix.mp hv
  exact in_prefix.mpr ⟨⟨vp,vx.trans xy⟩,vm⟩

private theorem outside {b s t x} (hx : x ∈ markPrefix b t) (hn : x ∉ markPrefix b s) : s < x := by
  obtain ⟨⟨xp,_⟩,xm⟩ := in_prefix.mp hx
  by_contra! hh
  exact hn (in_prefix.mpr ⟨⟨xp,hh⟩,xm⟩)

theorem row_card (b : ℕ → ℕ) (N x : ℕ) (hx : x ≤ N) :
    ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card =
      (markPrefix b (N+x)).card-(markPrefix b x).card := by
  classical
  have sets : (markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N) =
      (markPrefix b (N+x)) \ (markPrefix b x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hf,yl,yu⟩ := mem_filter.mp hy
      obtain ⟨⟨yp,_⟩,ym⟩ := in_prefix.mp hf
      exact mem_sdiff.mpr ⟨in_prefix.mpr ⟨⟨yp,by omega⟩,ym⟩,
        fun bad => (Nat.not_lt_of_ge (in_prefix.mp bad).1.2) yl⟩
    · intro hy
      obtain ⟨hmem,notmem⟩ := mem_sdiff.mp hy
      have high := (in_prefix.mp hmem).1.2
      exact mem_filter.mpr ⟨prefix_mono b (by omega) hmem,outside hmem notmem,by omega⟩
  rw [sets,card_sdiff_of_subset (prefix_mono b (by omega))]

/-- An explicit local error for replacing every partner count by the count
through N. At most two length-L interval counts control the first L rows. -/
theorem localization (b : ℕ → ℕ) (h : Consistent b) (N L : ℕ) :
    let F (t : ℕ) := (markPrefix b t).card
    let E := markPrefix b N
    let w (x : ℕ) := Nat.sqrt (N/x)
    let D := max (F L) (F (N+L)-F N)
    let noise := ∑ x ∈ E, (if x≤L then D else F (2*N))*w x
    F N*(∑ x ∈ E, w x) ≤ value b N+noise ∧ value b N ≤ F N*(∑ x ∈ E, w x)+noise := by
  classical
  intro F E w D noise
  let q (x : ℕ) := ((markPrefix b (2*N)).filter (fun y => x<y ∧ y≤x+N)).card
  let c (x : ℕ) := if x≤L then D else F (2*N)
  have mono : Monotone F := fun _ _ hh => card_le_card (prefix_mono b hh)
  have rows (x) (hx : x ∈ E) : q x ≤ F N+c x ∧ F N ≤ q x+c x := by
    have bounded := (in_prefix.mp hx).1.2
    by_cases low : x ≤ L
    · have hrow : q x = F (N+x)-F x := row_card b N x bounded
      have h₁ := mono low
      have h₂ := mono (show N+x≤N+L by omega)
      have h₃ := mono (show N≤N+x by omega)
      have h₄ := mono (show x≤N+x by omega)
      have h₅ : F L ≤ D := le_max_left _ _
      have h₆ : F (N+L)-F N ≤ D := le_max_right _ _
      rw [show c x = D by simp [c,low]]
      omega
    · have ht : q x ≤ F (2*N) := card_filter_le _ _
      have hm := mono (show N≤2*N by omega)
      rw [show c x=F (2*N) by simp [c,low]]
      omega
  have lower (x) (hx : x ∈ E) : F N*w x ≤ q x*w x + c x*w x := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (rows x hx).2
  have upper (x) (hx : x ∈ E) : q x*w x ≤ F N*w x + c x*w x := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (rows x hx).1
  have hl := sum_le_sum lower
  have hu := sum_le_sum upper
  rw [sum_add_distrib,←mul_sum] at hl hu
  change F N*(∑ x ∈ E,w x) ≤ value b N+(∑ x ∈ E,c x*w x) ∧
    value b N ≤ F N*(∑ x ∈ E,w x)+(∑ x ∈ E,c x*w x)
  rw [value_rows b h N]
  exact ⟨hl,hu⟩

/-- Each of the two possible small-row errors obeys the exact Sidon bound. -/
theorem local_capacity (b : ℕ → ℕ) (h : Consistent b) (N L : ℕ) :
    let F (t : ℕ) := (markPrefix b t).card
    let D := max (F L) (F (N+L)-F N)
    D^2 ≤ D+2*L := by
  classical
  intro F D
  have left := interval_capacity b h (markPrefix b L) L (fun _ hx => (in_prefix.mp hx).2)
    (fun x _ y hy => (Nat.sub_le y x).trans (in_prefix.mp hy).1.2)
  let T := (markPrefix b (N+L)) \ (markPrefix b N)
  have members (x) (hx : x ∈ T) : Mark b x ∧ N < x ∧ x ≤ N+L := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp hx
    exact ⟨(in_prefix.mp yes).2,outside yes no,(in_prefix.mp yes).1.2⟩
  have right := interval_capacity b h T L (fun _ hx => (members _ hx).1)
    (fun x hx y hy => by have h₁ := (members x hx).2.1; have h₂ := (members y hy).2.2; omega)
  have eq : T.card=F (N+L)-F N := card_sdiff_of_subset (prefix_mono b (by omega))
  rw [eq] at right
  change (max (F L) (F (N+L)-F N))^2 ≤ (max (F L) (F (N+L)-F N))+2*L
  rcases le_total (F L) (F (N+L)-F N) with le|le
  · rwa [max_eq_right le]
  · rw [max_eq_left le]; exact left

end Erdos1191.EndpointTriangle

#print axioms Erdos1191.EndpointTriangle.row_card
#print axioms Erdos1191.EndpointTriangle.localization
#print axioms Erdos1191.EndpointTriangle.local_capacity
