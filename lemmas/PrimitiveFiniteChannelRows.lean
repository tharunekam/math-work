import lemmas.PrimitiveBaseRows
import lemmas.PrimitiveEdgeRow
import lemmas.PrimitiveChannelModuli

namespace PrimitiveSelector
open Truncation

/-- Pointwise checked local edges in an indexed interval form exactly the
ordered path consumed by the binary-norm exclusion theorem. -/
theorem channelRows_of_interval (p : Nat → Nat) (R c shift i n : Nat)
    (steps : ∀ j, i ≤ j → j < i+n → ChannelStep (p j) (p (j+1)) R c shift) :
    ChannelRows R c shift (p i) (segment p (i+1) n) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    refine ⟨steps i (Nat.le_refl _) (by omega), ih (i+1) ?_⟩
    intro j lo hi
    exact steps j (by omega) (by omega)

/-- Rows on the path with first edge 3→7. -/
noncomputable def sevenRow (i : Nat) : WeightedNormRow :=
  channelRow sevenSeed threeToSeven 0 3 i (firstChannelUnit i)

/-- Rows on the path with first edge 3→31. -/
noncomputable def thirtyOneRow (i : Nat) : WeightedNormRow :=
  channelRow thirtyOneSeed threeToThirtyOne 1 2 i (secondChannelUnit i)

theorem sevenRow_modulus (i : Nat) :
    (sevenRow i).modulus = channelWeight sevenSeed threeToSeven i := rfl

theorem thirtyOneRow_modulus (i : Nat) :
    (thirtyOneRow i).modulus = channelWeight thirtyOneSeed threeToThirtyOne i := rfl

/-- The positive modulus product of an indexed list equals the product used
by the cutoff estimate, including the empty prefix. -/
theorem product_range (w : Nat → Nat) (n : Nat) :
    ((List.range n).map w).prod = edgeProduct w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append_nat, ih]
    simp [edgeProduct]

/-- Combine globally satisfied norm rows along one path in index order. -/
theorem sevenRows_of_global (R t : Nat)
    (global : ∀ i, i < t →
      (sevenRow i).weight * R % (sevenRow i).modulus = (sevenRow i).target % (sevenRow i).modulus) :
    ChannelRows R 0 3 3 (segment (channelPrime sevenSeed) 1 t) := by
  apply channelRows_of_interval (channelPrime sevenSeed) R 0 3 0 t
  intro i _ hi
  exact channelRow_step sevenSeed threeToSeven 0 3 i (firstChannelUnit i) R
    (global i (by omega))

theorem thirtyOneRows_of_global (R u : Nat)
    (global : ∀ i, i < u →
      (thirtyOneRow i).weight * R % (thirtyOneRow i).modulus =
        (thirtyOneRow i).target % (thirtyOneRow i).modulus) :
    ChannelRows R 1 2 3 (segment (channelPrime thirtyOneSeed) 1 u) := by
  apply channelRows_of_interval (channelPrime thirtyOneSeed) R 1 2 0 u
  intro i _ hi
  exact channelRow_step thirtyOneSeed threeToThirtyOne 1 2 i (secondChannelUnit i) R
    (global i (by omega))

/-- Concrete CRT rows in the order of the three base constraints and the two
ascending finite paths. Prefix lengths count edges, including the seed edge. -/
noncomputable def selectorRows (k t u : Nat) : List WeightedNormRow :=
  ([baseEight,baseNine,baseFive k] ++ (List.range t).map sevenRow) ++
    (List.range u).map thirtyOneRow

theorem selectorRows_moduli (k t u : Nat) :
    (selectorRows k t u).map WeightedNormRow.modulus =
      ([8,9,5^(2*k+1)] ++ (List.range t).map (channelWeight sevenSeed threeToSeven)) ++
      (List.range u).map (channelWeight thirtyOneSeed threeToThirtyOne) := by
  simp only [selectorRows, List.map_append, List.map_cons, List.map_nil, List.map_map]
  rfl

noncomputable def selectorModulus (k t u : Nat) : Nat :=
  72*5^(2*k+1)*edgeProduct (channelWeight sevenSeed threeToSeven) t*
    edgeProduct (channelWeight thirtyOneSeed threeToThirtyOne) u

theorem selectorRows_product (k t u : Nat) :
    ((selectorRows k t u).map WeightedNormRow.modulus).prod = selectorModulus k t u := by
  rw [selectorRows_moduli, List.prod_append_nat, List.prod_append_nat, product_range, product_range]
  simp only [List.prod_cons, List.prod_nil, Nat.mul_one, selectorModulus, ← Nat.mul_assoc]

private theorem all_selectorRows (P : WeightedNormRow → Prop) (k t u : Nat)
    (a : P baseEight) (b : P baseNine) (c : P (baseFive k))
    (s : ∀ i, P (sevenRow i)) (v : ∀ i, P (thirtyOneRow i)) :
    ∀ r ∈ selectorRows k t u, P r := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · rcases List.mem_append.mp left with base | seven
    · have eqs : r = baseEight ∨ r = baseNine ∨ r = baseFive k := by simpa using base
      rcases eqs with rfl | rfl | rfl
      · exact a
      · exact b
      · exact c
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp seven
      exact s i
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp right
    exact v i

/-- Simultaneously realize the three base constraints and both entire ordered
paths. Its exact spacing is the modulus certified by two_channel_cutoffs. -/
theorem finite_channel_coordinates (k t u B : Nat) (hk : 0 < k) :
    ∃ x y : Nat, B ≤ x ∧ x < B+selectorModulus k t u ∧ y < selectorModulus k t u ∧
      (9+x^2+y^2)%8=6 ∧ (9+x^2+y^2)%9=1 ∧
      (9+x^2+y^2)%5^(2*k+1)=25^k ∧
      ChannelRows (9+x^2+y^2) 0 3 3 (segment (channelPrime sevenSeed) 1 t) ∧
      ChannelRows (9+x^2+y^2) 1 2 3 (segment (channelPrime thirtyOneSeed) 1 u) := by
  have pos : ∀ r ∈ selectorRows k t u, 0 < r.modulus :=
    all_selectorRows _ k t u (by decide) (by decide) (Nat.pow_pos (by decide))
      (fun i => channelRow_positive sevenSeed threeToSeven 0 3 i (firstChannelUnit i))
      (fun i => channelRow_positive thirtyOneSeed threeToThirtyOne 1 2 i (secondChannelUnit i))
  have valid : ∀ r ∈ selectorRows k t u, r.Valid :=
    all_selectorRows _ k t u baseEight_valid baseNine_valid (baseFive_valid hk)
      (fun i => channelRow_valid sevenSeed threeToSeven 0 3 i (firstChannelUnit i))
      (fun i => channelRow_valid thirtyOneSeed threeToThirtyOne 1 2 i (secondChannelUnit i))
  have pair : ((selectorRows k t u).map WeightedNormRow.modulus).Pairwise Nat.Coprime := by
    rw [selectorRows_moduli]
    simpa only [List.append_assoc] using channelModuliPairwise k t u
  obtain ⟨x, y, hx, hxx, hy, all⟩ := weighted_norm_crt (selectorRows k t u) B pos pair valid
  rw [selectorRows_product] at hxx hy
  have h8 : 1*(9+x^2+y^2)%8=6 := all baseEight (by simp [selectorRows])
  have h9 : 1*(9+x^2+y^2)%9=1 := all baseNine (by simp [selectorRows])
  have h5 : 1*(9+x^2+y^2)%5^(2*k+1)=25^k%5^(2*k+1) :=
    all (baseFive k) (by simp [selectorRows])
  have small : 25^k < 5^(2*k+1) := by
    have id : 5^(2*k) = 25^k := by rw [Nat.pow_mul]
    have positive : 0 < 5^(2*k) := Nat.pow_pos (by decide)
    rw [← id, Nat.pow_succ]
    omega
  rw [Nat.one_mul, Nat.mod_eq_of_lt small] at h5
  refine ⟨x,y,hx,hxx,hy,by simpa only [Nat.one_mul] using h8,
    by simpa only [Nat.one_mul] using h9,h5,sevenRows_of_global _ t ?_,thirtyOneRows_of_global _ u ?_⟩
  · intro i hi
    apply all
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · intro i hi
    apply all
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

#print axioms channelRows_of_interval
#print axioms product_range
#print axioms selectorRows_moduli
#print axioms selectorRows_product
#print axioms finite_channel_coordinates

end PrimitiveSelector
