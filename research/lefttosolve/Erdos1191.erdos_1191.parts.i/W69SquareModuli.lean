import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! # Arbitrarily sparse supports of squares modulo composite integers -/

namespace Erdos1191Research

/-- The square residues represented in the interval from zero through `m-1`. -/
def squareResidues (m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun a => a*a % m

theorem square_mod_mem {m : ℕ} (hm : 0 < m) (x : ℕ) : x*x % m ∈ squareResidues m := by
  exact Finset.mem_image.mpr ⟨x%m, Finset.mem_range.mpr (Nat.mod_lt _ hm), (Nat.mul_mod x x m).symm⟩

private theorem lt_of_mem_squareResidues {m x : ℕ} (hm : 0 < m) (hx : x ∈ squareResidues m) :
    x < m := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  exact Nat.mod_lt _ hm

/-- In odd modulus `2k+1`, one of the two signs of a square root is at most `k`. -/
theorem squareResidues_card_odd (k : ℕ) : (squareResidues (2*k+1)).card ≤ k+1 := by
  let q := 2*k+1
  let F := (Finset.range (k+1)).image fun r => r*r % q
  have sub : squareResidues q ⊆ F := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
    have hr' : r < q := Finset.mem_range.mp hr
    by_cases h : r ≤ k
    · exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
    · refine Finset.mem_image.mpr ⟨q-r, Finset.mem_range.mpr ?_, ?_⟩
      · dsimp [q] at *
        omega
      · apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
        rw [Nat.cast_mul, Nat.cast_sub hr'.le, ZMod.natCast_self, zero_sub, neg_mul_neg, Nat.cast_mul]
  have hf : F.card ≤ (Finset.range (k+1)).card := Finset.card_image_le
  exact (Finset.card_le_card sub).trans (by simpa only [Finset.card_range] using hf)

/-- Simultaneous reduction modulo coprime factors is injective on canonical
residues. In particular, the numbers of square residues are submultiplicative. -/
theorem squareResidues_card_mul {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hc : m.Coprime q) :
    (squareResidues (m*q)).card ≤ (squareResidues m).card * (squareResidues q).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun x : ℕ => (x%m,x%q))
  · intro z hz
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_product.mpr
    change (r*r%(m*q))%m ∈ squareResidues m ∧ (r*r%(m*q))%q ∈ squareResidues q
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m q), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q m)]
    exact ⟨square_mod_mem hm r, square_mod_mem hq r⟩
  · intro x hx y hy he
    have hd : x ≡ y [MOD m*q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    have hx' := lt_of_mem_squareResidues (Nat.mul_pos hm hq) hx
    have hy' := lt_of_mem_squareResidues (Nat.mul_pos hm hq) hy
    change x%(m*q) = y%(m*q) at hd
    rwa [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hd

/-- Begin at modulus 15 and adjoin the coprime odd factor `2m+1` at each step. -/
theorem exists_sparse_square_modulus (C : ℕ) : ∃ m > 0, C * (squareResidues m).card < m := by
  have build (k : ℕ) : ∃ m, 1 < m ∧ (k+2) * (squareResidues m).card < m := by
    induction k with
    | zero =>
      exact ⟨15, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨m, hm, hsmall⟩ := ih
      let q := 2*m+1
      have hq : 0 < q := Nat.succ_pos _
      have hc : m.Coprime q := by
        have hmod : q%m = 1 := by simp [q, Nat.add_mod, Nat.mod_eq_of_lt hm]
        change m.gcd q = 1
        rw [Nat.gcd_rec m q, hmod, Nat.gcd_one_left]
      have hprod := squareResidues_card_mul (by omega : 0 < m) hq hc
      have hfactor : (k+3)*(m+1) ≤ (k+2)*q := by dsimp [q]; nlinarith
      refine ⟨m*q, by dsimp [q]; nlinarith, ?_⟩
      calc
        (k+1+2)*(squareResidues (m*q)).card ≤
            (k+3)*((squareResidues m).card*(m+1)) :=
          Nat.mul_le_mul_left _ (hprod.trans (Nat.mul_le_mul_left _ (squareResidues_card_odd m)))
        _ = (squareResidues m).card*((k+3)*(m+1)) := by ring
        _ ≤ (squareResidues m).card*((k+2)*q) := Nat.mul_le_mul_left _ hfactor
        _ = ((k+2)*(squareResidues m).card)*q := by ring
        _ < m*q := Nat.mul_lt_mul_of_pos_right hsmall hq
  obtain ⟨m,hm,hs⟩ := build C
  exact ⟨m, by omega, (Nat.mul_le_mul_right _ (by omega : C ≤ C+2)).trans_lt hs⟩

end Erdos1191Research
