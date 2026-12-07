import UpperPaletteExcess

namespace PinnedPencils.Linear
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances)

/-- A numerical two-frequency consequence for an arbitrary distinguished set
of centres. The additive n term counts at most the first incidence at each site. -/
theorem two_upper_centre_cost (A W : Finset Plane) (sub : W⊆A) (K : ℕ) (pos : 0<K)
    {d e : ℝ} (different : d≠e) (dA : d∈top K (lengths A)) (eA : e∈top K (lengths A)) :
    (∑x∈A,(W.filter (fun w=>dist x w∈({d,e}:Finset ℝ))).card) ≤
      A.card+(256*K^2+32*K)*W.card := by
  classical
  let P : Finset ℝ := {d,e}
  have subP : P⊆top K (lengths A) := by
    intro r hr
    rcases mem_insert.mp hr with eq|eq
    · simpa [eq] using dA
    · simpa [mem_singleton.mp eq] using eA
  have h := upper_palette_excess A W sub K pos P subP
  let degree (x : Plane) := (W.filter (fun w=>dist x w∈P)).card
  have rows : (∑x∈A,degree x)≤A.card+∑x∈A,(degree x-1) := by
    calc
      _≤∑x∈A,(1+(degree x-1)) := sum_le_sum (fun x _=>by omega)
      _=_ := by rw [sum_add_distrib]; simp
  have sz : P.card=2 := card_pair different
  rw [sz] at h
  have coeff : 64*(2:ℕ)^2*K^2+16*2*K=256*K^2+32*K := by ring
  rw [coeff] at h
  exact rows.trans (Nat.add_le_add_left h _)

/-- Every sufficiently shallow site pins many globally frequent distances.
This dichotomy uses only the actual sites and the canonical convex-peel vertex
test. Its error is linear in the number of points deleted to expose o. -/
theorem shallow_vertex_linear_dichotomy (A Q : Finset Plane) (sub : Q⊆A) (o : Plane) (ho : o∈Q)
    (vertex : o∉convexHull ℝ (↑(Q.erase o) : Set Plane)) :
    A.card≤2+2*((rareDistances A).card+1)^2 ∨
    A.card+2≤(256*((rareDistances A).card+2)^2+32*((rareDistances A).card+2))*((A\Q).card+1)+
      4*(4*((rareDistances A).card+1)+1)*((rareDistances A).card+2)*
        ((rareDistances A).card+(pinnedFrequent A o).card+1) := by
  classical
  let R := (rareDistances A).card
  let K := R+2
  let coefficient := 256*K^2+32*K
  let W := insert o (A\Q)
  have subW : W⊆A := insert_subset (sub ho) sdiff_subset
  have c : W.card≤(A\Q).card+1 := card_insert_le _ _
  by_cases enough : K≤(lengths A).card
  · by_cases size : 3≤Q.card
    · right
      apply shallow_of_centre_excess A Q sub o size
        (Erdos132.RobustPencilIncidence.exposed_of_peel_vertex Q ho vertex) enough
      intro d hd e he ne
      have hit := two_upper_centre_cost A W subW K (by dsimp [K]; omega) ne hd he
      exact hit.trans (Nat.add_le_add_left (Nat.mul_le_mul_left coefficient c) _)
    · right
      have rem := card_sdiff_of_subset sub
      have big : 4≤coefficient := by dsimp [coefficient,K]; omega
      have scaled := Nat.mul_le_mul_right ((A\Q).card+1) big
      change A.card+2≤coefficient*((A\Q).card+1)+_
      omega
  · left
    by_cases enoughSites : 2≤A.card
    · have h := OMA.R_erdos_132_R2.card_sub_two_le_two_mul_sq A enoughSites
      change A.card-2≤2*(lengths A).card^2 at h
      have limit : (lengths A).card≤R+1 := by dsimp [K] at enough; omega
      have s : (lengths A).card^2≤(R+1)^2 := by simpa only [pow_two] using Nat.mul_le_mul limit limit
      change A.card≤2+2*(R+1)^2
      omega
    · omega

end PinnedPencils.Linear
#print axioms PinnedPencils.Linear.two_upper_centre_cost
#print axioms PinnedPencils.Linear.shallow_vertex_linear_dichotomy
