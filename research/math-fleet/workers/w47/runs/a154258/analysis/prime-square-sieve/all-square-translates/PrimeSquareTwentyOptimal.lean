import PrimeSquareTwentyCover
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace SunA154258.RadiusTwenty

private def nthPrime : Fin 8 → ℕ := ![3,5,7,11,13,17,19,23]
private def shift : Fin 8 → ℕ := ![2,6,8,10,12,14,18,20]

private theorem next_prime {i : Fin 7} {p : ℕ} (hp : p.Prime)
    (lo : nthPrime i.castSucc < p) : nthPrime i.succ ≤ p := by
  by_cases h : 23≤p
  · have top : ∀ i : Fin 8, nthPrime i≤23 := by decide +kernel
    exact le_trans (top _) h
  · have finite : ∀ (i : Fin 7) (p : Fin 23), p.val.Prime →
        nthPrime i.castSucc < p.val → nthPrime i.succ ≤ p.val := by decide +kernel
    exact finite i ⟨p,by omega⟩ hp lo

/-- Eight distinct odd prime divisors force the product of the first eight odd primes. -/
private theorem cost_of_eight {M : ℕ} (pos : 0<M) (s : Finset ℕ) (card : s.card=8)
    (good : ∀ p∈s, p.Prime ∧ 2<p ∧ p∣M) : modulus ≤ M := by
  classical
  let e := s.orderIsoOfFin card
  let f : Fin 8 → ℕ := fun i => (e i).val
  have strict : StrictMono f := fun _ _ lt => e.strictMono lt
  have fp (i : Fin 8) := good (f i) (e i).property
  have low0 : 3≤f 0 := (fp 0).2.1
  have low1 : 5≤f 1 := by
    have before := strict (show (0:Fin 8)<1 by decide)
    exact (next_prime (i:=0) (fp 1).1) (by change 3<f 1; omega)
  have low2 : 7≤f 2 := by
    have before := strict (show (1:Fin 8)<2 by decide)
    exact (next_prime (i:=1) (fp 2).1) (by change 5<f 2; omega)
  have low3 : 11≤f 3 := by
    have before := strict (show (2:Fin 8)<3 by decide)
    exact (next_prime (i:=2) (fp 3).1) (by change 7<f 3; omega)
  have low4 : 13≤f 4 := by
    have before := strict (show (3:Fin 8)<4 by decide)
    exact (next_prime (i:=3) (fp 4).1) (by change 11<f 4; omega)
  have low5 : 17≤f 5 := by
    have before := strict (show (4:Fin 8)<5 by decide)
    exact (next_prime (i:=4) (fp 5).1) (by change 13<f 5; omega)
  have low6 : 19≤f 6 := by
    have before := strict (show (5:Fin 8)<6 by decide)
    exact (next_prime (i:=5) (fp 6).1) (by change 17<f 6; omega)
  have low7 : 23≤f 7 := by
    have before := strict (show (6:Fin 8)<7 by decide)
    exact (next_prime (i:=6) (fp 7).1) (by change 19<f 7; omega)
  have lb (i : Fin 8) : nthPrime i≤f i := by fin_cases i <;> assumption
  let W := Finset.univ.image f
  have property (q : ℕ) (hq : q∈W) : q.Prime ∧ 2<q ∧ q∣M := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact fp i
  let V := ∏ q ∈ W, q
  have fact : V.primeFactors=W := Nat.primeFactors_prod (fun q h => (property q h).1)
  have subs : V.primeFactors⊆M.primeFactors := by
    rw [fact]
    intro q h
    exact Nat.mem_primeFactors.mpr ⟨(property q h).1,(property q h).2.2,pos.ne'⟩
  have dv := (Nat.prod_primeFactors_dvd_iff pos.ne').mpr subs
  rw [fact] at dv
  have repr : V=∏ i : Fin 8, f i := by
    dsimp [V,W]
    rw [Finset.prod_image (fun _ _ _ _ eq => strict.injective eq)]
  have input : modulus=∏ i : Fin 8, nthPrime i := by decide +kernel
  calc
    modulus = ∏ i : Fin 8, nthPrime i := input
    _ ≤ ∏ i : Fin 8, f i := Finset.prod_le_prod' (fun i _ => lb i)
    _ = V := repr.symm
    _ ≤ M := Nat.le_of_dvd pos dv

/-- A reduced odd-prime sieve which covers the whole radius-twenty square
window needs modulus at least 111546435. Even the eight designated lower
offsets already force this bound. -/
theorem least_modulus {M a : ℕ} (pos : 0<M) (unit : a.Coprime M)
    (sieve : ∀ m : ℕ, m.Prime → 20<m → m≡a [MOD M] →
      ∀ d∈EightSquareOffsets.offsets, ∃ q : ℕ, q.Prime ∧ 2<q ∧ q∣M ∧ q∣m*m-d) :
    modulus ≤ M := by
  classical
  obtain ⟨m,large,pm,res⟩ := Nat.forall_exists_prime_gt_and_modEq 20 pos.ne' unit
  have inside : ∀ i : Fin 8, shift i∈EightSquareOffsets.offsets := by decide +kernel
  have sep : Function.Injective shift := by decide +kernel
  choose v hv using (fun i : Fin 8 => sieve m pm large res (shift i) (inside i))
  have inj : Function.Injective v := by
    intro i j same
    by_contra different
    have ne : shift i≠shift j := fun eq => different (sep eq)
    have co := EightSquareOffsets.pairwise_coprime pm large (inside i) (inside j) ne
    have right : v i ∣ m*m-shift j := by rw [same]; exact (hv j).2.2.2
    exact (hv i).1.ne_one (Nat.gcd_eq_one_iff.mp co (v i) (hv i).2.2.2 right)
  let s := Finset.univ.image v
  have card : s.card=8 := by simp [s,Finset.card_image_of_injective _ inj]
  apply cost_of_eight pos s card
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact ⟨(hv i).1,(hv i).2.1,(hv i).2.2.1⟩

#print axioms least_modulus
end SunA154258.RadiusTwenty
