import Std

namespace Erdos552.ExpansionThreshold

/-- A concrete minimum-degree threshold suffices throughout the cut argument. -/
theorem threshold {d c n : Nat} (hd : 45*c + 240 < d) (hn : n ≤ (d+c)^2) :
    15*n + 240*d < 16*(d*d) := by
  have hc : c ≤ d := by omega
  have hcc := Nat.mul_le_mul_left c hc
  have margin := Nat.mul_lt_mul_of_pos_right hd (show 0 < d by omega)
  grind

/-- A set occupying at least a sixteenth of the vertices sees more than
fifteen sixteenths of them. The incidence hypothesis allows overlapping sides. -/
theorem largeNeighborhood {n d x g : Nat} (hx : 0 < x) (large : n ≤ 16*x)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) :
    15*n < 16*g := by
  apply Classical.byContradiction
  intro h
  have bad : 16*g ≤ 15*n := by omega
  have u := Nat.mul_le_mul_right (d+x) bad
  have v := Nat.mul_le_mul_left (15*d) large
  have gap := Nat.mul_lt_mul_of_pos_right scale hx
  have count := Nat.mul_le_mul_left 16 inc
  grind

/-- A nonempty set occupying at most a sixteenth sees at least five times
as many vertices. -/
theorem smallNeighborhood {n d x g : Nat} (hx : 0 < x) (small : 16*x ≤ n)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) :
    5*x ≤ g := by
  have factor : 5*(d+x) ≤ d*d := by omega
  have count := Nat.mul_le_mul_right x factor
  have mul : (5*x)*(d+x) ≤ g*(d+x) := by grind
  exact Nat.le_of_mul_le_mul_right mul (by omega)

/-- When a deletion of fewer than N/8 vertices leaves a union of components
with at most 3N/4 vertices, that union has size below N/16. -/
theorem noMiddle {n d h x g : Nat} (cut : 8*h < n) (upper : 4*x ≤ 3*n)
    (within : g ≤ x+h) (scale : 15*n + 240*d < 16*(d*d))
    (inc : d*d*x ≤ g*(d+x)) : 16*x < n := by
  apply Classical.byContradiction
  intro bad
  have big := largeNeighborhood (n:=n) (d:=d) (x:=x) (g:=g) (by omega) (by omega) scale inc
  omega

/-- If a nonempty remainder contains representatives for all but the
largest component, the component count is at most half the cut size. -/
theorem smallRemainder {n d h x g q : Nat} (hx : 0 < x) (small : 16*x ≤ n)
    (within : g ≤ x+h) (reps : q ≤ 1+x) (scale : 15*n + 240*d < 16*(d*d))
    (inc : d*d*x ≤ g*(d+x)) : 2*q ≤ h := by
  have hb := smallNeighborhood hx small scale inc
  omega

/-- Component representatives form an independent set. If an independent
set has more than zero vertices, its neighbors lie in its complement. -/
theorem independentBound {n d x g : Nat} (hn : 0 < n) (disjoint : x+g ≤ n)
    (scale : 15*n + 240*d < 16*(d*d)) (inc : d*d*x ≤ g*(d+x)) : 16*x < n := by
  apply Classical.byContradiction
  intro bad
  have hb := largeNeighborhood (n:=n) (d:=d) (x:=x) (g:=g) (by omega) (by omega) scale inc
  omega

private theorem crossing {n : Nat} (pos : 0 < n) (parts : List Nat)
    (small : ∀ a ∈ parts, 16*a < n) (big : n ≤ 16*parts.sum) :
    ∃ L : List Nat, L.Sublist parts ∧ n ≤ 16*L.sum ∧ 16*L.sum < 2*n := by
  induction parts with
  | nil => simp at big; omega
  | cons a tail ih =>
    by_cases enough : n ≤ 16*tail.sum
    · obtain ⟨L, sub, lo, hi⟩ := ih (fun b hb => small b (by simp [hb])) enough
      exact ⟨L, sub.cons a, lo, hi⟩
    · have first := small a (by simp)
      refine ⟨a :: tail, .refl _, big, ?_⟩
      simp only [List.sum_cons]
      omega

private theorem len_le_sum {L : List Nat} (pos : ∀ a ∈ L, 0 < a) :
    L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := pos a (by simp)
    have hb := ih (fun b hb => pos b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem erase_sum {a : Nat} (L : List Nat) (mem : a ∈ L) :
    L.sum = a + (L.erase a).sum := by
  induction L with
  | nil => simp at mem
  | cons b T ih =>
    by_cases h : b = a
    · subst b; simp
    · have hm : a ∈ T := by simpa [h, Ne.symm h] using mem
      simp [h, ih hm, Nat.add_left_comm]

/-- Every union of components can use only its own vertices and the deleted
set as neighbors. Choosing one representative per component gives an
independent set. These two incidence counts already imply the cut inequality
on the number of surviving components, with an explicit threshold. -/
theorem componentBound {n d h : Nat} (parts : List Nat) (two : 2 ≤ parts.length)
    (pos : ∀ a ∈ parts, 0 < a) (total : h + parts.sum = n)
    (scale : 15*n + 240*d < 16*(d*d))
    (unions : ∀ L : List Nat, L.Sublist parts →
      ∃ g : Nat, g ≤ h + L.sum ∧ d*d*L.sum ≤ g*(d + L.sum))
    (representatives : ∃ g : Nat, parts.length + g ≤ n ∧
      d*d*parts.length ≤ g*(d + parts.length)) : 2*parts.length ≤ h := by
  obtain ⟨g, disjoint, count⟩ := representatives
  have ind := independentBound (by omega : 0<n) disjoint scale count
  by_cases cut : n ≤ 8*h
  · omega
  have noMid (L : List Nat) (sub : L.Sublist parts) (upper : 4*L.sum ≤ 3*n) :
      16*L.sum < n := by
    obtain ⟨a, ha, hi⟩ := unions L sub
    exact noMiddle (by omega) upper (by omega : a ≤ L.sum + h) scale hi
  have giant : ∃ a ∈ parts, 3*n < 4*a := by
    apply Classical.byContradiction
    intro missing
    have small (a : Nat) (ha : a ∈ parts) : 16*a < n := by
      have bound : 4*a ≤ 3*n := by
        by_cases b : 4*a ≤ 3*n
        · exact b
        · exact False.elim (missing ⟨a, ha, by omega⟩)
      simpa using noMid [a] (List.singleton_sublist.mpr ha) (by simpa using bound)
    obtain ⟨L, sub, lo, hi⟩ := crossing (by omega : 0<n) parts small (by omega)
    have contradiction := noMid L sub (by omega)
    omega
  obtain ⟨a, ha, big⟩ := giant
  let L := parts.erase a
  have sub : L.Sublist parts := List.erase_sublist
  have sum : parts.sum = a + L.sum := erase_sum parts ha
  have len : L.length = parts.length - 1 := List.length_erase_of_mem ha
  have nonempty := len_le_sum (L:=L) (fun b hb => pos b (sub.subset hb))
  have small := noMid L sub (by omega)
  obtain ⟨z, hz, hi⟩ := unions L sub
  exact smallRemainder (n:=n) (x:=L.sum) (by omega) (by omega)
    (by omega : z ≤ L.sum + h) (by omega) scale hi

#print axioms threshold
#print axioms largeNeighborhood
#print axioms smallNeighborhood
#print axioms noMiddle
#print axioms smallRemainder
#print axioms independentBound
#print axioms componentBound

end Erdos552.ExpansionThreshold
