prelude
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas
import Init.Data.Int.Pow
import Init.Omega
import Init.RCases

namespace Erdos39.DyadicRowPlacement

def place (j : Nat) (value : Nat → Int) (base x : Nat) : Nat :=
  2^j+(value x-value base).toNat

private theorem least_cons (a : Nat) (xs : List Nat) :
    ∃ m ∈ a::xs, ∀ x ∈ a::xs, m≤x := by
  induction xs generalizing a with
  | nil => exact ⟨a,by simp,by simp⟩
  | cons b xs ih =>
    obtain ⟨m,hm,hl⟩ := ih b
    by_cases h : a≤m
    · refine ⟨a,List.mem_cons_self,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hr
      · exact Nat.le_refl _
      · exact Nat.le_trans h (hl x hr)
    · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hr
      · omega
      · exact hl x hr

/-- Translate a finite marked rank list into its dyadic interval.
Every integer difference of two placed points is exactly the original
difference, with a common base even when the mark values are signed. -/
theorem row {j : Nat} (ranks : List Nat) (value : Nat → Int)
    (ne : ranks ≠ []) (nd : ranks.Nodup)
    (geom : ∀ x ∈ ranks, ∀ y ∈ ranks, x<y →
      0<value y-value x ∧ value y-value x<((2^j:Nat):Int)) :
    ∃ base ∈ ranks, (ranks.map (place j value base)).Nodup ∧
      (ranks.map (place j value base)).length=ranks.length ∧
      (∀ a ∈ ranks.map (place j value base), 2^j≤a ∧ a<2^(j+1)) ∧
      (∀ x ∈ ranks, ∀ y ∈ ranks,
        (place j value base y:Int)-(place j value base x:Int)=value y-value x) := by
  obtain ⟨base,hbase,hle⟩ : ∃ m ∈ ranks, ∀ x ∈ ranks, m≤x := by
    cases ranks with
    | nil => exact False.elim (ne rfl)
    | cons a as => exact least_cons a as
  have cell (x : Nat) (hx : x ∈ ranks) :
      0≤value x-value base ∧ value x-value base<((2^j:Nat):Int) := by
    by_cases same : x=base
    · subst x
      have hp := Nat.pow_pos (n:=j) (by decide : 0<2)
      omega
    · have less : base<x := by have := hle x hx; omega
      have h := geom base hbase x hx less
      omega
  have raw (x : Nat) (hx : x ∈ ranks) :
      (place j value base x:Int)=((2^j:Nat):Int)+(value x-value base) := by
    have hn := (cell x hx).1
    simp only [place, Int.natCast_add, Int.toNat_of_nonneg hn]
  have inject (x : Nat) (hx : x ∈ ranks) (y : Nat) (hy : y ∈ ranks)
      (e : place j value base x=place j value base y) : x=y := by
    have h₁ := raw x hx
    have h₂ := raw y hy
    by_cases less : x<y
    · have := (geom x hx y hy less).1; omega
    · by_cases greater : y<x
      · have := (geom y hy x hx greater).1; omega
      · omega
  refine ⟨base,hbase,?_,List.length_map _,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro x y hx hy hxy e
    exact hxy (inject x hx y hy e)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have h₁ := raw x hx
    have h₂ := cell x hx
    rw [Nat.pow_succ]
    omega
  · intro x hx y hy
    rw [raw x hx,raw y hy]
    omega

end Erdos39.DyadicRowPlacement
