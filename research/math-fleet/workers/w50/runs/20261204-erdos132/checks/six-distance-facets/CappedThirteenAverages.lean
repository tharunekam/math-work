import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace Erdos132.CappedThirteenAverages
open Finset

def Uniform (row : Fin 6 → Nat) : Prop := ∀ c, row c=11
def Dodecagon (row : Fin 6 → Nat) : Prop :=
  ∃ d : Fin 6, ∀ c, row c=if c=d then 6 else 12

/-- The two numerical deletion profiles force every global multiplicity to
be thirteen. Each card is constant modulo six, and eleven is a unit modulo six. -/
theorem all_thirteen (freq : Fin 6 → Nat) (card : Fin 13 → Fin 6 → Nat)
    (profiles : ∀ i, Uniform (card i) ∨ Dodecagon (card i))
    (cap : ∀ c, freq c≤15) (survives : ∀ i c, card i c≤freq c)
    (total : ∑ c, freq c=78) (mean : ∀ c, ∑ i, card i c=11*freq c) :
    ∀ c, freq c=13 := by
  have someU : ∃ i, Uniform (card i) := by
    by_contra none
    have bounded (c : Fin 6) : freq c≤12 := by
      have zero (i : Fin 13) : card i c ≡ 0 [MOD 6] := by
        rcases profiles i with u|⟨d,eq⟩
        · exact False.elim (none ⟨i,u⟩)
        · by_cases same : c=d
          · simpa only [eq,if_pos same] using (show (6:Nat)≡0 [MOD 6] by decide)
          · simpa only [eq,if_neg same] using (show (12:Nat)≡0 [MOD 6] by decide)
      have sum : (∑ i, card i c) ≡ 0 [MOD 6] := Nat.ModEq.sum_zero (fun i _ => zero i)
      rw [mean] at sum
      change (11*freq c)%6=0%6 at sum
      have hc := cap c
      omega
    have upper : (∑ c, freq c) ≤ ∑ _c : Fin 6, 12 := sum_le_sum (fun c _=>bounded c)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
    omega
  obtain ⟨base,uniform⟩ := someU
  have lower (c : Fin 6) : 11≤freq c := (uniform c) ▸ survives base c
  have congruent (c e : Fin 6) : (∑ i, card i c) ≡ (∑ i, card i e) [MOD 6] := by
    apply Nat.ModEq.sum
    intro i _
    rcases profiles i with u|⟨d,eq⟩
    · rw [u c,u e]
    · by_cases hc : c=d <;> by_cases he : e=d <;> simp [eq,hc,he,Nat.ModEq]
  have equal (c e : Fin 6) : freq c=freq e := by
    have h := congruent c e
    rw [mean c,mean e] at h
    change (11*freq c)%6=(11*freq e)%6 at h
    have hc := cap c
    have he := cap e
    have lc := lower c
    have le := lower e
    omega
  have duplicate : (∑ c, freq c) = ∑ _c : Fin 6, freq 0 :=
    sum_congr rfl (fun c _ => equal c 0)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at duplicate
  intro c
  have same := equal c 0
  omega

/-- A D deletion is the regular twelve-gon, whose monochromatic degrees
are at most two. In every other deletion this leaves at least ten edges
of every globally thirteen-fold hue. The distinguished D card would then
be the sole card with a six-fold hue, contrary to its canonical mean. -/
theorem all_uniform (freq : Fin 6 → Nat) (card : Fin 13 → Fin 6 → Nat)
    (profiles : ∀ i, Uniform (card i) ∨ Dodecagon (card i))
    (cap : ∀ c, freq c≤15) (survives : ∀ i c, card i c≤freq c)
    (total : ∑ c, freq c=78) (mean : ∀ c, ∑ i, card i c=11*freq c)
    (otherLower : ∀ i, Dodecagon (card i) → ∀ j, j≠i → ∀ c, 10≤card j c) :
    ∀ i, Uniform (card i) := by
  have global := all_thirteen freq card profiles cap survives total mean
  intro i
  rcases profiles i with yes|dodec
  · exact yes
  · exfalso
    obtain ⟨c,short⟩ := dodec
    have small : card i c=6 := by simpa using short c
    have others (j : Fin 13) (ne : j≠i) : Uniform (card j) := by
      rcases profiles j with u|⟨e,bad⟩
      · exact u
      · have low := otherLower i ⟨c,short⟩ j ne e
        have six : card j e=6 := by simpa using bad e
        omega
    have subtotal : ∑ j∈univ.erase i, card j c=132 := by
      calc ∑ j∈univ.erase i, card j c = ∑ _j∈(univ : Finset (Fin 13)).erase i, 11 :=
             sum_congr rfl (fun j hj => others j (mem_erase.mp hj).1 c)
           _=132 := by simp
    have splitSum := sum_erase_add (s:=(univ : Finset (Fin 13)))
      (f:=fun j => card j c) (mem_univ i)
    rw [subtotal,small,mean c,global c] at splitSum
    omega

end Erdos132.CappedThirteenAverages
#print axioms Erdos132.CappedThirteenAverages.all_thirteen
#print axioms Erdos132.CappedThirteenAverages.all_uniform
