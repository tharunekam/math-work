import PrimeCompression
import ClippedDiameter

/-! An admissible-diameter bound on the quotient positions of a discarded prime
row gives a sharper conversion from unrestricted to primorial covers. -/

namespace WheelPrimeCompression
open WheelAdmissible WheelClipped

/-- The affine map with unit slope permutes residue classes at each old prime. -/
theorem affine_misses {u q r : ℕ} (hq : q.Prime) (large : u < q) (a : ℕ → ℕ)
    (S : Finset ℕ) (miss : ∀ j ∈ S, ¬ Hits a u (r+q*j)) : AdmissibleBelow u S := by
  intro p small hp
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  let f (i : Fin p) : Fin p := ⟨(r+q*i.val)%p, Nat.mod_lt _ hp.pos⟩
  have inj : Function.Injective f := by
    intro i j same
    have h : r+q*i.val ≡ r+q*j.val [MOD p] := congrArg Fin.val same
    have eq := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' r h)
    exact Fin.ext (eq.eq_of_lt_of_lt i.isLt j.isLt)
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj ⟨a p%p,Nat.mod_lt _ hp.pos⟩
  have bh : r+q*b.val ≡ a p [MOD p] := congrArg Fin.val hb
  refine ⟨b.val,b.isLt,?_⟩
  intro j hj bad
  exact miss j hj ⟨p,small,hp,((bad.mul_left q).add_left r).trans bh⟩

/-- All positions that miss the old primes on one large prime row have at most
m distinct quotient indices whenever their index interval fits the clipped diameter. -/
theorem packed_residual_card {P : Finset ℕ} {a : ℕ → ℕ} {H u m : ℕ}
    (primes : ∀ q ∈ P, q.Prime) (covered : RowsCover P a H)
    (width : H/(u+1)+1 ≤ diameter u (m+1)) :
    (residual a u 0 H).card ≤ (P.filter (fun q => u < q)).card * m := by
  classical
  let T := P.filter (fun q => u < q)
  let L := H/(u+1)+1
  let point (q j : ℕ) := a q%q+q*j
  let J (q : ℕ) := (Finset.range L).filter (fun j => ¬Hits a u (point q j))
  let sites (q : ℕ) := (J q).image (point q)
  have cap (q : ℕ) (hq : q ∈ T) : (sites q).card ≤ m := by
    obtain ⟨hqP,large⟩ := Finset.mem_filter.mp hq
    apply Finset.card_image_le.trans
    apply (exact_threshold.mp width) 0 (J q)
    · intro j hj
      have hjL := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hjL⟩
    · exact affine_misses (primes q hqP) large a (J q) (fun _ hj => (Finset.mem_filter.mp hj).2)
  have all : residual a u 0 H ⊆ T.biUnion sites := by
    intro n hn
    obtain ⟨lo,hi,miss⟩ := mem_residual.mp hn
    have nH : n ≤ H := by simpa only [Nat.zero_add] using hi
    obtain ⟨q,qP,hit⟩ := covered n (Finset.mem_Icc.mpr ⟨by omega,nH⟩)
    have large : u < q := by
      by_contra! small
      exact miss ⟨q,small,primes q qP,hit⟩
    have equal : point q (n/q) = n := by
      change a q%q+q*(n/q) = n
      rw [← (show n%q = a q%q from hit)]
      exact Nat.mod_add_div n q
    have jL : n/q < L :=
      Nat.lt_succ_of_le (Nat.div_le_div nH large (Nat.succ_ne_zero u))
    refine Finset.mem_biUnion.mpr ⟨q,Finset.mem_filter.mpr ⟨qP,large⟩,?_⟩
    exact Finset.mem_image.mpr ⟨n/q,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr jL,by simpa only [equal] using miss⟩,equal⟩
  calc
    _ ≤ (T.biUnion sites).card := Finset.card_le_card all
    _ ≤ ∑ q ∈ T, (sites q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, m := Finset.sum_le_sum cap
    _ = _ := by simp [T]

/-- Applies directly to signed starting points in the canonical Erdős 970 definition. -/
theorem jacobsthal_le_of_packed_reserve {R : Finset ℕ} {k u z m : ℕ}
    (uz : u ≤ z) (fresh : ∀ p ∈ R, u < p ∧ p ≤ z ∧ p.Prime)
    (width : (Erdos687.Y z+1)/(u+1)+1 ≤ diameter u (m+1))
    (capacity : k*m ≤ R.card) :
    Erdos970.jacobsthalFunction k ≤ Erdos687.Y z+1 := by
  classical
  let H := Erdos687.Y z+1
  have uniform : Erdos970.IsJacobsthalBound k H := by
    intro modulus pos size t
    by_contra no
    have bad (i : ℕ) (hi : i < H) : ¬(t+i).natAbs.Coprime modulus := fun h => no ⟨i,hi,h⟩
    obtain ⟨a,cover⟩ := rows_of_coprime_free pos bad
    have room := (packed_residual_card (fun q hq => Nat.prime_of_mem_primeFactors hq) cover width).trans
      ((Nat.mul_le_mul_right m ((Finset.card_filter_le _ _).trans size)).trans capacity)
    have empty : ∀ n ∈ Finset.Icc 1 0, Hits a u n := by
      intro n hn
      have h := Finset.mem_Icc.mp hn
      omega
    obtain ⟨b,_,done⟩ := patch (N := 0) (L := H) uz empty fresh room
    have impossible : H ≤ Erdos687.Y z :=
      le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
        ⟨primorial z,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
        (show Green46.IsCoveredByResidues z H from ⟨b,by simpa only [Nat.zero_add] using done⟩)
    dsimp [H] at impossible
    omega
  exact Nat.sInf_le uniform

#print axioms affine_misses
#print axioms packed_residual_card
#print axioms jacobsthal_le_of_packed_reserve
end WheelPrimeCompression
