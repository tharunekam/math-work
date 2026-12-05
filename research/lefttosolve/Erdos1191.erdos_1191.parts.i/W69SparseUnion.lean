import W69PrimeDensity
import W69SquareModuli

/-! # Finite unions of sparse tail residue supports -/

namespace Erdos1191Research

open Filter Topology

/-- The tail lies in an arbitrarily small fraction of the classes of some modulus. -/
def SparseTailResidues (A : Set ℕ) : Prop :=
  ∀ C : ℕ, ∃ m > 0, ∃ R : Finset ℕ, C*R.card < m ∧
    ∃ T : ℕ, ∀ x ∈ A, T ≤ x → x%m ∈ R

private def lifted (R : Finset ℕ) (m n : ℕ) : Finset ℕ :=
  (R ×ˢ Finset.range n).image (fun p => p.1 + m*p.2)

private theorem card_lifted (R : Finset ℕ) (m n : ℕ) :
    (lifted R m n).card ≤ R.card * n := by
  have h : (lifted R m n).card ≤ (R ×ˢ Finset.range n).card := Finset.card_image_le
  simpa only [Finset.card_product, Finset.card_range] using h

private theorem mem_lifted (R : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : ℕ) (hx : x%m ∈ R) : x%(m*n) ∈ lifted R m n := by
  let y := x%(m*n)
  have hlt : y < m*n := Nat.mod_lt _ (Nat.mul_pos hm hn)
  have hq : y/m < n := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [Nat.mul_comm] using hlt)
  have hr : y%m ∈ R := by
    change x%(m*n)%m ∈ R
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m n)]
    exact hx
  exact Finset.mem_image.mpr ⟨(y%m,y/m), Finset.mem_product.mpr ⟨hr,Finset.mem_range.mpr hq⟩,
    Nat.mod_add_div y m⟩

/-- Two unrelated moduli can be lifted to their product with at most the sum
of the two support fractions. This does not require them to be coprime. -/
theorem sparseTailResidues_union {A B : Set ℕ} (ha : SparseTailResidues A)
    (hb : SparseTailResidues B) : SparseTailResidues (A ∪ B) := by
  intro C
  obtain ⟨m,hm,R,hR,T,hT⟩ := ha (2*C)
  obtain ⟨n,hn,S,hS,U,hU⟩ := hb (2*C)
  refine ⟨m*n, Nat.mul_pos hm hn, lifted R m n ∪ lifted S n m, ?_, max T U, ?_⟩
  · have hcard := (Finset.card_union_le (lifted R m n) (lifted S n m)).trans
        (Nat.add_le_add (card_lifted R m n) (card_lifted S n m))
    apply (Nat.mul_le_mul_left C hcard).trans_lt
    have hr := Nat.mul_lt_mul_of_pos_right hR hn
    have hs := Nat.mul_lt_mul_of_pos_right hS hm
    nlinarith only [hr,hs]
  · intro x hx hlarge
    rcases hx with ha' | hb'
    · exact Finset.mem_union_left _ (mem_lifted R hm hn x (hT x ha' ((le_max_left _ _).trans hlarge)))
    · apply Finset.mem_union_right
      rw [Nat.mul_comm m n]
      exact mem_lifted S hn hm x (hU x hb' ((le_max_right _ _).trans hlarge))

/-- A Sidon set whose sufficiently large members are each prime or square has
zero critical liminf. Both types of terms may occur infinitely often. -/
theorem critical_liminf_of_eventually_prime_or_square_sidon (A : Set ℕ) (hs : IsSidon A)
    (hmix : ∃ T : ℕ, ∀ x ∈ A, T ≤ x → x.Prime ∨ IsSquare x) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 := by
  classical
  by_cases hfin : A.Finite
  · obtain ⟨N,hN⟩ := hfin.bddAbove
    apply critical_liminf_of_eventually_prime_sidon A hs
    exact ⟨N+1, fun x hx hlarge => ((Nat.not_lt_of_ge (hN hx)) hlarge).elim⟩
  · let P := {x : ℕ | x.Prime}
    let S := {x : ℕ | IsSquare x}
    have hp : SparseTailResidues P :=
      sparse_residues_of_eventually_prime P ⟨0,fun _ hx _ => hx⟩
    have hsq : SparseTailResidues S := by
      intro C
      obtain ⟨m,hm,h⟩ := exists_sparse_square_modulus C
      refine ⟨m,hm,squareResidues m,h,0,?_⟩
      rintro _ ⟨r,rfl⟩ _
      exact square_mod_mem hm r
    obtain ⟨T,hT⟩ := hmix
    apply critical_liminf_of_sparse_residues A hfin hs
    intro C
    obtain ⟨m,hm,R,hR,U,hU⟩ := sparseTailResidues_union hp hsq C
    refine ⟨m,hm,R,hR,max T U,fun x hx hlarge => ?_⟩
    exact hU x (hT x hx ((le_max_left _ _).trans hlarge)) ((le_max_right _ _).trans hlarge)

/-- Erdős 1191(i) for every Sidon subset of the union of the primes and squares. -/
theorem critical_liminf_of_prime_or_square_sidon (A : Set ℕ) (hs : IsSidon A)
    (hmix : ∀ x ∈ A, x.Prime ∨ IsSquare x) :
    liminf (fun n : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 n).ncard / (n : ℝ) ^ (1/2 : ℝ) *
        Real.log n ^ (1/2 : ℝ))) atTop = 0 :=
  critical_liminf_of_eventually_prime_or_square_sidon A hs ⟨0,fun x hx _ => hmix x hx⟩

end Erdos1191Research
