prelude
import PhaseHalving

namespace Rule30FiniteDecoding
open Rule30WrapPhase (total)

private theorem add (u v : Nat→Nat) (n : Nat) : total (fun t=>u t+v t) n=total u n+total v n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [total,ih];omega

private theorem zero_total (n : Nat) : total (fun _=>0) n=0 := by
  induction n with | zero=>rfl | succ n ih=>simp only [total,ih]

private theorem swap (f : Nat→Nat→Nat) (n b : Nat) :
    total (fun t=>total (f t) b) n=total (fun c=>total (fun t=>f t c) n) b := by
  induction b with
  | zero=>exact zero_total n
  | succ b ih=>simp only [total,add,ih]

private theorem monotone (f g : Nat→Nat) (n : Nat) (h : ∀t,t<n→f t≤g t) : total f n≤total g n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [total,total];exact Nat.add_le_add (ih fun t ht=>h t (by omega)) (h n (by omega))

private theorem singleton (a n : Nat) : total (fun t=>if a=t then 1 else 0) n=if a<n then 1 else 0 := by
  induction n with
  | zero=>simp [total]
  | succ n ih=>simp only [total,ih];split <;> split <;> split <;> omega

private theorem point (f : Nat→Nat) (c b : Nat) (inside : c<b) : f c≤total f b := by
  induction b with
  | zero=>omega
  | succ b ih=>
    rw [total]
    by_cases eq:c=b
    · subst c;omega
    · have prev:=ih (by omega)
      omega

/-- If every positive observation can be reconstructed from a code below b, the number of
positive observations in the block cannot exceed b. -/
theorem bound (f : Nat→Bool) (dec : Nat→Nat) (n b : Nat)
    (covers : ∀t,t<n→f t=true→∃c,c<b ∧ dec c=t) :
    total (fun t=>if f t then 1 else 0) n≤b := by
  let hits:=fun t c:Nat=>if dec c=t then 1 else 0
  have upper:=monotone (fun t=>if f t then 1 else 0) (fun t=>total (hits t) b) n (by
    intro t lt
    cases ok:f t
    · exact Nat.zero_le _
    · obtain ⟨c,small,eq⟩:=covers t lt ok
      have h:=point (hits t) c b small
      simpa only [hits,eq,if_true] using h)
  rw [swap hits] at upper
  have one (j : Nat) : total (fun _=>1) j=j:=by
    induction j with | zero=>rfl | succ j ih=>rw [total,ih]
  rw [←one b]
  apply Nat.le_trans upper
  apply monotone;intro c _
  change total (fun t=>if dec c=t then 1 else 0) n≤1
  rw [singleton];split <;> decide

end Rule30FiniteDecoding
#print axioms Rule30FiniteDecoding.bound
