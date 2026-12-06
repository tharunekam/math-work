import Mathlib

/-! Auxiliary candidate for the degree-26 negative certificate transfer.
Uses the previously checked W104/W23 split-root proof pattern, but neither
the input divisor nor the output polynomial need be irreducible.
This is not a registered proof; the exact packed arithmetic and census join remain. -/

namespace MathFleet.W104.DivisorPacking
open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

/-- A divisor of the full field polynomial has its full degree in distinct
roots. If it divides an output test applied to P, every root maps into one
of at most degree(h) permitted outputs. -/
theorem divisor_degree_le
    (F L : Type*) [Field F] [Field L] [Fintype L] [Algebra F L]
    (G h P : F[X]) (B : ℕ) (hh : h ≠ 0)
    (hG : G ∣ X^(Fintype.card L)-X)
    (hD : G ∣ h.comp P)
    (hsmall : ∀ b : L, ((Finset.univ : Finset L).filter
      (fun a => aeval a P=b)).card ≤ B) :
    G.natDegree ≤ h.natDegree * B := by
  classical
  let q := Fintype.card L
  let c := algebraMap F L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVR : (X^q-X : L[X]).roots = Finset.univ.val :=
    FiniteField.roots_X_pow_card_sub_X L
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [hVR, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  have hd : G.map c ∣ (X^q-X : L[X]) := by
    simpa [c,q] using Polynomial.map_dvd (algebraMap F L) hG
  have hg0 : G.map c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hV0 hd
  have hh0 : h.map c ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F L).injective).mpr hh
  have hn : (G.map c).roots.Nodup := by
    apply Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hV0 hd)
    rw [hVR]
    exact Finset.univ.nodup
  let s := (G.map c).roots.toFinset
  let t := (h.map c).roots.toFinset
  have hs : G.natDegree = s.card := by
    calc
      _ = (G.map c).natDegree := (Polynomial.natDegree_map c).symm
      _ = (G.map c).roots.card := (hVS.of_dvd hV0 hd).natDegree_eq_card_roots
      _ = _ := (Multiset.toFinset_card_of_nodup hn).symm
  have ht : t.card ≤ h.natDegree := by
    calc
      _ ≤ (h.map c).roots.card := Multiset.toFinset_card_le _
      _ ≤ _ := Polynomial.card_roots_map_le_natDegree h
  have hmaps : ∀ a ∈ s, aeval a P ∈ t := by
    intro a ha
    have he : aeval a G = 0 := by
      simpa only [s, Multiset.mem_toFinset, Polynomial.mem_roots hg0,
        Polynomial.IsRoot.def, c, Polynomial.eval_map_algebraMap] using ha
    have ho : aeval (aeval a P) h = 0 := by
      rw [← Polynomial.aeval_comp]
      obtain ⟨k,hk⟩ := hD
      rw [hk,map_mul,he,zero_mul]
    simpa only [t, Multiset.mem_toFinset, Polynomial.mem_roots hh0,
      Polynomial.IsRoot.def, c, Polynomial.eval_map_algebraMap] using ho
  have hb (b : L) : (s.filter (fun a => aeval a P=b)).card ≤ B := by
    refine le_trans (Finset.card_le_card ?_) (hsmall b)
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,(Finset.mem_filter.mp ha).2⟩
  calc
    G.natDegree = s.card := hs
    _ = ∑ b ∈ t, (s.filter (fun a => aeval a P=b)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _b ∈ t, B := Finset.sum_le_sum (fun b _ => hb b)
    _ = t.card * B := by simp [Nat.mul_comm]
    _ ≤ h.natDegree * B := Nat.mul_le_mul_right B ht

def tracePoly : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n+1 => tracePoly n + X^(2^n)

def squareTranslate : (ZMod 2)[X] := X^2-X

theorem tracePoly_comp (n : ℕ) :
    (tracePoly n).comp squareTranslate = X^(2^n)-X := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => simp [tracePoly]
  | succ n ih =>
    rw [tracePoly, Polynomial.add_comp, ih, Polynomial.pow_comp, Polynomial.X_comp]
    unfold squareTranslate
    rw [sub_pow_char_pow (p:=2)]
    have hp : ((X : (ZMod 2)[X])^2)^(2^n) = X^(2^(n+1)) := by
      rw [← pow_mul, Nat.pow_succ, Nat.mul_comm 2 (2^n)]
    rw [hp]
    ring

theorem comp_dvd {F : Type*} [Field F] {G h S : F[X]} (hd : G ∣ h) :
    G.comp S ∣ h.comp S := by
  obtain ⟨k,hk⟩ := hd
  exact ⟨k.comp S, by rw [hk,Polynomial.mul_comp]⟩

/-- Degree of a packed trace divisor, transferred to the full field without
any choice of irreducible modulus or field embedding. -/
theorem packed_degree_bound
    (L : Type*) [Field L] [Fintype L] [Algebra (ZMod 2) L]
    (n B : ℕ) (hq : Fintype.card L=2^n)
    (G h P : (ZMod 2)[X]) (hh : h ≠ 0)
    (hG : G ∣ tracePoly n) (hD : G ∣ h.comp P)
    (hsmall : ∀ b : L, ((Finset.univ : Finset L).filter
      (fun a => aeval a (P.comp squareTranslate)=b)).card ≤ B) :
    G.natDegree * 2 ≤ h.natDegree * B := by
  have hv : G.comp squareTranslate ∣ X^(Fintype.card L)-X := by
    rw [hq,← tracePoly_comp]
    exact comp_dvd hG
  have hd : G.comp squareTranslate ∣ h.comp (P.comp squareTranslate) := by
    rw [← Polynomial.comp_assoc]
    exact comp_dvd hD
  have hS : squareTranslate.natDegree = 2 := by
    have hc : Fintype.card (ZMod 2) = 2 := by simp
    have hlt : 1 < Fintype.card (ZMod 2) := by rw [hc]; decide
    simpa only [squareTranslate,hc] using
      FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod 2) hlt
  have h := divisor_degree_le (ZMod 2) L (G.comp squareTranslate) h
    (P.comp squareTranslate) B hh hv hd hsmall
  rwa [Polynomial.natDegree_comp,hS] at h

end
end MathFleet.W104.DivisorPacking

#print axioms MathFleet.W104.DivisorPacking.divisor_degree_le
#print axioms MathFleet.W104.DivisorPacking.tracePoly_comp
#print axioms MathFleet.W104.DivisorPacking.packed_degree_bound
