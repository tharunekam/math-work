import Mathlib

/-! Elementary counting estimates for reciprocal primes in the nine
quadratic-nonresidue classes modulo 19. -/

namespace Sierpinski.ElementaryNonresidues

def squareClass (r : ℕ) : Bool := [0,1,4,5,6,7,9,11,16,17].contains r
def good (n : ℕ) : Bool := squareClass (n%19)
def badPrime (q : ℕ) : Prop := q.Prime ∧ good q = false

instance (q : ℕ) : Decidable (badPrime q) := by unfold badPrime; infer_instance

private theorem closed : ∀ a b : Fin 19, squareClass a.val=true → squareClass b.val=true →
    squareClass ((a.val*b.val)%19)=true := by decide +kernel

theorem good_mul {a b : ℕ} (ha : good a=true) (hb : good b=true) :
    good (a*b)=true := by
  simpa only [good,Nat.mul_mod] using
    (closed ⟨a%19,Nat.mod_lt _ (by decide)⟩ ⟨b%19,Nat.mod_lt _ (by decide)⟩ ha hb)

theorem bad_has_bad_prime {n : ℕ} (hn : good n=false) :
    ∃ q : ℕ, badPrime q ∧ q ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : n≠0 := by
      rintro rfl
      exact (by decide : good 0 ≠ false) hn
    have h1 : n≠1 := by
      rintro rfl
      exact (by decide : good 1 ≠ false) hn
    have hn2 : 2≤n := by omega
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ n := Nat.minFac_dvd n
    by_cases hg : good q=true
    · have hrest : good (n/q)=false := by
        cases hr : good (n/q) with
        | false => rfl
        | true =>
          have hh := good_mul hr hg
          rw [Nat.div_mul_cancel hqd,hn] at hh
          contradiction
      have hlt : n/q<n := Nat.div_lt_self (by omega) hq.one_lt
      obtain ⟨r,hr,hrd⟩ := ih (n/q) hlt hrest
      exact ⟨r,hr,hrd.trans ⟨q,(Nat.div_mul_cancel hqd).symm⟩⟩
    · exact ⟨q,⟨hq,by simpa using hg⟩,hqd⟩

def hits (a D X q : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => q ∣ a+D*i)

theorem hits_le_blocks {a D X q : ℕ} (hc : q.Coprime D) :
    (hits a D X q).card ≤ X/q+1 := by
  rw [← Finset.card_range (X/q+1)]
  apply Finset.card_le_card_of_injOn (fun i => i/q)
  · intro i hi
    have hlo := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hlo)))
  · intro i hi j hj he
    have di := (Finset.mem_filter.mp hi).2
    have dj := (Finset.mem_filter.mp hj).2
    have hsum : a+D*i ≡ a+D*j [MOD q] :=
      (Nat.modEq_zero_iff_dvd.mpr di).trans (Nat.modEq_zero_iff_dvd.mpr dj).symm
    have hres : i ≡ j [MOD q] :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' a hsum)
    change i%q=j%q at hres
    calc
      i = i%q+q*(i/q) := (Nat.mod_add_div i q).symm
      _ = j%q+q*(j/q) := by rw [hres,he]
      _ = j := Nat.mod_add_div j q

theorem hits_le_multiples {a D X q : ℕ} (ha : 0<a) (hD : 0<D) (hq : 0<q) :
    (hits a D X q).card ≤ (a+D*X)/q := by
  have hcard : (Finset.Icc 1 ((a+D*X)/q)).card = (a+D*X)/q := by simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun i => (a+D*i)/q)
  · intro i hi
    obtain ⟨hlt,hd⟩ := Finset.mem_filter.mp hi
    have hiX := (Finset.mem_range.mp hlt).le
    have hn : 0<a+D*i := by omega
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hq,
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hiX) a)⟩
  · intro i hi j hj he
    have di := (Finset.mem_filter.mp hi).2
    have dj := (Finset.mem_filter.mp hj).2
    have hsum : a+D*i = a+D*j := by
      calc
        a+D*i = ((a+D*i)/q)*q := (Nat.div_mul_cancel di).symm
        _ = ((a+D*j)/q)*q := by rw [he]
        _ = a+D*j := Nat.div_mul_cancel dj
    exact Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel hsum)

/-- A progression covered by medium and large prime factors satisfies a
finite estimate with no errors proportional to the number of large primes. -/
theorem finite_cover {a D X : ℕ} (ha : 0<a) (hD : 0<D) (medium large : Finset ℕ)
    (hM : ∀ q ∈ medium, q.Coprime D) (hL : ∀ q ∈ large, 0<q)
    (covered : ∀ i<X, ∃ q ∈ medium ∪ large, q ∣ a+D*i) :
    X ≤ (∑ q ∈ medium, (X/q+1)) + ∑ q ∈ large, ((a+D*X)/q) := by
  classical
  let f := hits a D X
  have sub : Finset.range X ⊆ medium.biUnion f ∪ large.biUnion f := by
    intro i hi
    obtain ⟨q,hq,hd⟩ := covered i (Finset.mem_range.mp hi)
    have hv : i ∈ f q := Finset.mem_filter.mpr ⟨hi,hd⟩
    rcases Finset.mem_union.mp hq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,h,hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,h,hv⟩)
  calc
    X = (Finset.range X).card := (Finset.card_range X).symm
    _ ≤ (medium.biUnion f ∪ large.biUnion f).card := Finset.card_le_card sub
    _ ≤ (medium.biUnion f).card+(large.biUnion f).card := Finset.card_union_le _ _
    _ ≤ (∑ q ∈ medium, (f q).card)+∑ q ∈ large, (f q).card :=
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ _ := Nat.add_le_add
      (Finset.sum_le_sum fun q hq => hits_le_blocks (hM q hq))
      (Finset.sum_le_sum fun q hq => hits_le_multiples ha hD (hL q hq))

end Sierpinski.ElementaryNonresidues
