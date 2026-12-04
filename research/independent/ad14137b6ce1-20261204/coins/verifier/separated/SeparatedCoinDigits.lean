import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

namespace IndependentCoins489584.Separated

open Finset

/-- The integer encoded by a finite set of binary exponents. -/
def value (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

/-- Every exponent of the mask is at most the available terminal position. -/
def Fits (L : ℕ) (S : Finset ℕ) : Prop := ∀ i ∈ S, i ≤ L

private theorem value_insert {S : Finset ℕ} {i : ℕ} (hi : i ∉ S) :
    value (insert i S) = 2^i + value S := by
  simp only [value, sum_insert hi]

private theorem value_erase {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    2^i + value (S.erase i) = value S := by
  exact Finset.add_sum_erase S (fun e : ℕ => (2:ℕ)^e) hi

/-- Recode an adjacent pair at a while absorbing a new digit at b.
If the upward carry hits b, its successor is vacant. -/
private theorem run_with_vacant_pair {S : Finset ℕ} {a b L : ℕ}
    (hS : Fits L S) (ha : a ∈ S) (ha1 : a+1 ∈ S) (ha2 : a+2 ∉ S)
    (hb : b ∉ S) (hb1 : b+1 ∉ S) (har : a+2 ≤ L) (hbr : b+1 ≤ L) :
    ∃ T : Finset ℕ, Fits L T ∧ T.card ≤ S.card ∧
      value T = value S + 2^a + 2^b := by
  let E := (S.erase a).erase (a+1)
  have ha1' : a+1 ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, ha1⟩
  have hsub (i : ℕ) (hi : i ∈ E) : i ∈ S :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
  have card0 := Finset.card_erase_add_one ha
  have card1 := Finset.card_erase_add_one ha1'
  have hecard : E.card + 2 = S.card := by dsimp [E]; omega
  have v0 := value_erase ha
  have v1 := value_erase ha1'
  have hev : 2^a + 2^(a+1) + value E = value S := by dsimp [E]; omega
  have hne (i : ℕ) (hi : i ∉ S) : i ∉ E := fun h => hi (hsub i h)
  by_cases heq : b=a+2
  · refine ⟨insert (b+1) E, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · exact hbr
      · exact hS i (hsub i hm)
    · rw [Finset.card_insert_of_notMem (hne _ hb1)]
      omega
    · rw [value_insert (hne _ hb1)]
      subst b
      simp only [pow_succ] at hev ⊢
      omega
  · have hbi : b ∉ insert (a+2) E := by simpa [heq] using hne b hb
    refine ⟨insert b (insert (a+2) E), ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hm
      · omega
      · rcases Finset.mem_insert.mp hm with rfl | ht
        · exact har
        · exact hS i (hsub i ht)
    · rw [Finset.card_insert_of_notMem hbi, Finset.card_insert_of_notMem (hne _ ha2)]
      omega
    · rw [value_insert hbi, value_insert (hne _ ha2)]
      simp only [pow_succ] at hev ⊢
      omega

/-- Top pairs in both signs can be replaced simultaneously by masks in the
same exponent range. Each count stays within its original bound, the signed
difference is preserved, and the sum of unsigned values strictly increases. -/
theorem opposite_runs_improve {P N : Finset ℕ} {a b L : ℕ}
    (hP : Fits L P) (hN : Fits L N) (dis : Disjoint P N)
    (pa : a ∈ P) (pa1 : a+1 ∈ P) (pa2 : a+2 ∉ P)
    (nb : b ∈ N) (nb1 : b+1 ∈ N) (nb2 : b+2 ∉ N)
    (har : a+2 ≤ L) (hbr : b+2 ≤ L) :
    ∃ P' N' : Finset ℕ, Fits L P' ∧ Fits L N' ∧
      P'.card ≤ P.card ∧ N'.card ≤ N.card ∧
      value P' + value N = value P + value N' ∧
      value P + value N < value P' + value N' := by
  have dis' := Finset.disjoint_left.mp dis
  obtain ⟨P',hP',pc,pv⟩ := run_with_vacant_pair hP pa pa1 pa2
    (fun h => dis' h nb) (fun h => dis' h nb1) har (by omega)
  obtain ⟨N',hN',nc,nv⟩ := run_with_vacant_pair hN nb nb1 nb2
    (dis' pa) (dis' pa1) hbr (by omega)
  refine ⟨P',N',hP',hN',pc,nc,?_,?_⟩
  · omega
  · rw [pv, nv]
    exact Nat.add_lt_add_of_lt_of_le
      ((Nat.lt_add_of_pos_right (Nat.two_pow_pos a)).trans_le (Nat.le_add_right _ _))
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end IndependentCoins489584.Separated

#print axioms IndependentCoins489584.Separated.opposite_runs_improve
