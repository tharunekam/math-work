import RamseyConditionalWord
import Init.Data.List.Count

namespace Erdos77Scheduling

open Finset

private theorem word_product {P : Type*} (hit : P → Bool) (q r : ℕ) (xs : List P) :
    (xs.map (fun p => if hit p then r else q)).prod =
      r^(xs.countP hit)*q^(xs.length-xs.countP hit) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    by_cases hp : hit p
    · simp only [List.map_cons,List.prod_cons,if_pos hp,List.countP_cons_of_pos hp,
        List.length_cons,ih,Nat.pow_succ]
      rw [show xs.length+1-(xs.countP hit+1)=xs.length-xs.countP hit by omega]
      ac_rfl
    · have small : xs.countP hit≤xs.length := List.countP_le_length
      simp only [List.map_cons,List.prod_cons,if_neg hp,List.countP_cons_of_neg hp,
        List.length_cons,ih]
      rw [show xs.length+1-xs.countP hit=(xs.length-xs.countP hit)+1 by omega,Nat.pow_succ]
      ac_rfl

private theorem bad_weight (q r N M c h : ℕ) (qr : q≤r) (cm : c≤M) (ch : c≤h) (hn : h≤N) :
    r^M*q^N≤(r^(M-c)*q^c)*(r^h*q^(N-h)) := by
  let P := r^(M-c)*q^c*r^c*q^(N-h)
  calc
    _ = P*q^(h-c) := by
      dsimp [P]
      calc
        _ = r^((M-c)+c)*q^((c+(N-h))+(h-c)) := by
          rw [show M-c+c=M by omega,show c+(N-h)+(h-c)=N by omega]
        _ = _ := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]; ac_rfl
    _ ≤ P*r^(h-c) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qr _)
    _ = _ := by
      dsimp [P]
      rw [show h=c+(h-c) by omega] at ⊢
      simp only [Nat.add_sub_cancel_left,Nat.pow_add]
      ac_rfl

/-- Integer generating-function certificate. The strict budget rules
out reaching even one forbidden count. Faces may have different caps. -/
theorem counts_below {P F : Type*} (A : Finset P) (faces : Finset F) (hit : P → F → Bool)
    (D q r M : ℕ) (cap : F → ℕ) (qr : q≤r) (bounded : ∀ f∈faces,cap f≤M)
    (room : (∑ f∈faces,(r^(M-cap f)*q^(cap f))*
      (∑ p∈A,if hit p f then r else q)^D) < A.card^D*(r^M*q^D)) :
    ∃ xs : List P, xs.length=D ∧ (∀ p∈xs,p∈A) ∧
      ∀ f∈faces,xs.countP (fun p => hit p f)<cap f := by
  classical
  let gain := fun p f => if hit p f then r else q
  let w := fun f => r^(M-cap f)*q^(cap f)
  obtain ⟨xs,hn,inside,low⟩ := exists_word A faces gain D w (r^M*q^D) room
  refine ⟨xs,hn,inside,?_⟩
  intro f hf
  by_contra! bad
  let h := xs.countP (fun p => hit p f)
  have bound : h≤D := hn ▸ (List.countP_le_length : h≤xs.length)
  have lower := bad_weight q r D M (cap f) h qr (bounded f hf) bad bound
  have single := Finset.single_le_sum
    (f := fun g => w g*(xs.map (fun p => gain p g)).prod) (fun g _ => Nat.zero_le _) hf
  have exactProd : (xs.map (fun p => gain p f)).prod=r^h*q^(D-h) := by
    simpa only [hn,h,gain] using word_product (fun p => hit p f) q r xs
  rw [exactProd] at single
  exact (Nat.not_lt_of_ge (lower.trans single)) low

end Erdos77Scheduling

#print axioms Erdos77Scheduling.counts_below
