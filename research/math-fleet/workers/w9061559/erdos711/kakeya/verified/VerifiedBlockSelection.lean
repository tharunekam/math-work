module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace BlockHall

/-- Uniform neighborhood lower bounds across disjoint blocks imply Hall's condition. -/
theorem amplify {I S : Type*} [Finite I] [DecidableEq S] {t : Nat}
    (ht : 0 < t) (N : I → Finset S) (block : Fin t → Finset S)
    (apart : ∀ b c, b ≠ c → Disjoint (block b) (block c))
    (localMass : ∀ D : Finset I, ∀ b : Fin t,
      D.card ≤ t * ((D.biUnion N) ∩ block b).card) :
    ∃ f : I → S, Function.Injective f ∧ ∀ i, f i ∈ N i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro D
  let V (b : Fin t) := (D.biUnion N) ∩ block b
  have count (A : Finset (Fin t)) :
      A.card * D.card ≤ t * (A.biUnion V).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert b A hb ih =>
      have disj : Disjoint (V b) (A.biUnion V) := by
        apply Finset.disjoint_left.mpr
        intro x hx hu
        obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.mp hu
        have diff : b ≠ c := fun eq => hb (eq ▸ hc)
        exact Finset.disjoint_left.mp (apart b c diff)
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      rw [Finset.card_insert_of_notMem hb, Nat.succ_mul, Finset.biUnion_insert,
        Finset.card_union_of_disjoint disj, Nat.mul_add]
      calc
        _ ≤ t * (A.biUnion V).card + t * (V b).card := Nat.add_le_add ih (localMass D b)
        _ = _ := Nat.add_comm _ _
  have total := count Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at total
  have first : D.card ≤ (Finset.univ.biUnion V).card :=
    Nat.le_of_mul_le_mul_left total ht
  apply first.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_inter.mp hv).1

#print axioms amplify

end BlockHall


namespace BlockCount

/-- If each of t disjoint lists of available positions has enough entries
to meet a 1/t fraction of the demand, their combined available positions
can meet the full cardinality demand. -/
theorem amplify {S : Type} {t demand : Nat} (positive : 0 < t)
    (blocks : List (List S)) (whole : List S) (number : blocks.length = t)
    (mass : ∀ B ∈ blocks, demand ≤ t * B.length)
    (distinct : blocks.flatten.Nodup) (covered : blocks.flatten ⊆ whole) :
    demand ≤ whole.length := by
  have count (L : List (List S))
      (good : ∀ B ∈ L, demand ≤ t * B.length) :
      L.length * demand ≤ t * L.flatten.length := by
    induction L with
    | nil => simp
    | cons B rest ih =>
      have hB := good B (List.mem_cons_self ..)
      have hrest := ih (fun C hc => good C (List.mem_cons_of_mem _ hc))
      simp only [List.length_cons, Nat.succ_mul, List.flatten_cons, List.length_append, Nat.mul_add]
      omega
  have total := count blocks mass
  rw [number] at total
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left total positive) (distinct.length_le_of_subset covered)

#print axioms amplify

end BlockCount


-- Exact definitional field bodies for a small dependency projection.
namespace Erdos711
def HasDivisibleDistinctTuple (n m L : ℕ) : Prop :=
  ∃ a : Fin n → ℕ, Function.Injective a ∧
    ∀ i : Fin n, m < a i ∧ a i < m + L ∧ (i.val + 1) ∣ a i
end Erdos711
namespace OMA.R_Erdos711_erdos_711_parts_i_R3
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∀ m, ∃ L,
    Erdos711.HasDivisibleDistinctTuple n m L ∧ L ^ j ≤ n ^ (j + 1)
end OMA.R_Erdos711_erdos_711_parts_i_R3
/-!
A modular arithmetic-progression expansion estimate and a finite disjoint-block
selection theorem imply the integer-power formulation of Erdős 711(i).

Chen–Korsky, arXiv:2607.26450, Appendix A, used disjoint Hall blocks for
fixed-length progression expansion. Upstream PR #116464 already isolated
small Hall families for the smooth-divisor step. This reduction uses
progressions modulo one integer p>n, with k and the expansion bound chosen
separately for each n and natural-power budget.

Credit: @tharunekam.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

/-- A block of n*k slots contains k consecutive multiples of every 1≤d≤n. -/
private theorem blockAP (m n k d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    ∃ a : ℕ, ∀ t : ℕ, t < k →
      m < a+t*d ∧ a+t*d ≤ m+n*k ∧ d ∣ a+t*d := by
  refine ⟨d*(m/d+1), ?_⟩
  intro t ht
  have decomp := Nat.div_add_mod m d
  have hmod := Nat.mod_lt m hd
  have hlo : m < d*(m/d+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hprod : (t+1)*d ≤ k*n := Nat.mul_le_mul (Nat.succ_le_of_lt ht) hn
  have halg : d*(m/d+1)+t*d = d*(m/d)+(t+1)*d := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  refine ⟨Nat.lt_of_lt_of_le hlo (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [halg, Nat.mul_comm n k]
    exact Nat.add_le_add (by omega) hprod
  · exact ⟨m/d+1+t, by rw [Nat.mul_add d (m/d+1) t, Nat.mul_comm t d]⟩

/-- Finite selection from disjoint blocks of neighborhoods. -/
def H1 : Prop :=
  ∀ n b : ℕ, 0 < b →
  ∀ (N : Fin n → Finset ℕ) (J : Fin b → Finset ℕ),
    (∀ u v : Fin b, u ≠ v → Disjoint (J u) (J v)) →
    (∀ D : Finset (Fin n), ∀ v : Fin b, D.card ≤ b * ((D.biUnion N) ∩ J v).card) →
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, f i ∈ N i

/-- For each power budget, one modulus and one progression length suffice.
The finite scalar b measures the maximum ratio of the number of distinct
directions from [1,n] to the number of occupied residues. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ N : ℕ, ∀ n ≥ N, ∃ p k b : ℕ,
    n < p ∧ 0 < k ∧ 0 < b ∧ (n*k*b+1)^j ≤ n^(j+1) ∧
    ∀ (D : Finset (Fin n)) (A : Finset ℕ), (∀ z ∈ A, z < p) →
      (∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A) →
      D.card ≤ b*A.card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R3.H2 := by
  classical
  intro select expand j hj
  obtain ⟨N₀, quantitative⟩ := expand j hj
  refine ⟨N₀, ?_⟩
  intro n hn m
  obtain ⟨p, k, b, hnp, _hk, hb, budget, modular⟩ := quantitative n hn
  let w := n*k
  let slots := Finset.range (m+w*b+1)
  let row (i : Fin n) := slots.filter (fun x => m < x ∧ (i.val+1) ∣ x)
  let block (v : Fin b) := slots.filter
    (fun x => m+w*v.val < x ∧ x ≤ m+w*(v.val+1))
  have apart : ∀ u v : Fin b, u ≠ v → Disjoint (block u) (block v) := by
    intro u v huv
    apply Finset.disjoint_left.mpr
    intro x hu hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have edge : m+w*(u.val+1) ≤ m+w*v.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)) m
      exact Nat.not_lt_of_ge (Nat.le_trans hu'.2 edge) hv'.1
    · have edge : m+w*(v.val+1) ≤ m+w*u.val :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)) m
      exact Nat.not_lt_of_ge (Nat.le_trans hv'.2 edge) hu'.1
  have mass : ∀ D : Finset (Fin n), ∀ v : Fin b,
      D.card ≤ b * ((D.biUnion row) ∩ block v).card := by
    intro D v
    let U := (D.biUnion row) ∩ block v
    let A := U.image (fun x => x % p)
    have bounded : ∀ z ∈ A, z < p := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.mod_lt _ (by omega)
    have aps : ∀ i ∈ D, ∃ a : ℕ, ∀ t : ℕ, t < k → (a+t*(i.val+1))%p ∈ A := by
      intro i hi
      obtain ⟨a, h⟩ := blockAP (m+w*v.val) n k (i.val+1) (Nat.succ_pos _) i.isLt
      refine ⟨a, ?_⟩
      intro t ht
      obtain ⟨lower, upper, divides⟩ := h t ht
      have top : m+w*v.val+n*k = m+w*(v.val+1) := by
        simp [w, Nat.mul_add, Nat.add_assoc]
      rw [top] at upper
      have endBound : m+w*(v.val+1) ≤ m+w*b :=
        Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.succ_le_of_lt v.isLt)) m
      have below : a+t*(i.val+1) ∈ slots :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans upper endBound))
      apply Finset.mem_image.mpr
      refine ⟨a+t*(i.val+1), Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨below, by omega, divides⟩⟩
      · exact Finset.mem_filter.mpr ⟨below, lower, upper⟩
    have size : A.card ≤ U.card := Finset.card_image_le
    exact (modular D A bounded aps).trans (Nat.mul_le_mul_left b size)
  obtain ⟨f, inj, mem⟩ := select n b hb row block apart mass
  refine ⟨n*k*b+1, ⟨f, inj, ?_⟩, budget⟩
  intro i
  obtain ⟨hslot, hlo, hdvd⟩ := Finset.mem_filter.mp (mem i)
  have upper := Finset.mem_range.mp hslot
  exact ⟨hlo, by simpa [w, Nat.add_assoc] using upper, hdvd⟩

end OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1

#print axioms OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.main


/-!
Each disjoint block contributes enough neighbors to meet a reciprocal
fraction of the demand. Summing over all blocks gives Hall's condition. -/

-- Credit: @tharunekam

theorem OMA.solution : OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.H1 := by
  intro n t ht N block apart localMass
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro D
  let V (b : Fin t) := (D.biUnion N) ∩ block b
  have count (A : Finset (Fin t)) :
      A.card * D.card ≤ t * (A.biUnion V).card := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert b A hb ih =>
      have disj : Disjoint (V b) (A.biUnion V) := by
        apply Finset.disjoint_left.mpr
        intro x hx hu
        obtain ⟨c, hc, hy⟩ := Finset.mem_biUnion.mp hu
        have diff : b ≠ c := fun eq => hb (eq ▸ hc)
        exact Finset.disjoint_left.mp (apart b c diff)
          (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
      rw [Finset.card_insert_of_notMem hb, Nat.succ_mul, Finset.biUnion_insert,
        Finset.card_union_of_disjoint disj, Nat.mul_add]
      calc
        _ ≤ t * (A.biUnion V).card + t * (V b).card := Nat.add_le_add ih (localMass D b)
        _ = _ := Nat.add_comm _ _
  have total := count Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at total
  have first : D.card ≤ (Finset.univ.biUnion V).card :=
    Nat.le_of_mul_le_mul_left total ht
  apply first.trans (Finset.card_le_card ?_)
  intro x hx
  obtain ⟨b, _, hv⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_inter.mp hv).1

#print axioms OMA.solution

namespace Kakeya711

/-- All multipliers sending at least one element of D to the prescribed r
are exactly r/d as d ranges over D. This applies to the group of nonzero
residues of any prime field. -/
theorem multiplier_mem {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) (r l : G) :
    l ∈ D.image (fun d => r*d⁻¹) ↔ ∃ d ∈ D, l*d=r := by
  constructor
  · intro h
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    exact ⟨d, hd, by simp [mul_assoc]⟩
  · rintro ⟨d, hd, eq⟩
    apply Finset.mem_image.mpr
    exact ⟨d, hd, by rw [←eq]; simp [mul_assoc]⟩

/-- For a uniform multiplier in a finite group the coverage probability is
therefore |D|/|G|. The finite card identity holds without commutativity. -/
theorem multiplier_count {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (r : G) :
    (Finset.univ.filter (fun l : G => l⁻¹*r ∈ D)).card = D.card := by
  classical
  have seteq : Finset.univ.filter (fun l : G => l⁻¹*r ∈ D) =
      D.image (fun d => r*d⁻¹) := by
    ext l
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [multiplier_mem]
    constructor
    · intro hd
      exact ⟨l⁻¹*r, hd, by simp [←mul_assoc]⟩
    · rintro ⟨d, hd, rfl⟩
      simpa [←mul_assoc] using hd
  rw [seteq]
  exact Finset.card_image_of_injective _ (fun _ _ h => inv_injective (mul_left_cancel h))

end Kakeya711

#print axioms Kakeya711.multiplier_mem
#print axioms Kakeya711.multiplier_count
