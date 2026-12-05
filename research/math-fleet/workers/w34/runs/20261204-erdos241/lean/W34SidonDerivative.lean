import W34GroupSigned
import W34HallProduct

/-! # Distinct finite differences of a graph contained in a B3 set -/

namespace W34SidonDerivative

open W34GroupSigned W34HallProduct

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C] [DecidableEq B] [DecidableEq C]

omit [DecidableEq B] [DecidableEq C] in
theorem derivative_injective {A : Finset (B × C)} (hB3 : IsB3 A)
    (f : B → C) (hf : ∀ i, (i,f i) ∈ A) {t : B} (ht : t≠0) :
    Function.Injective (fun i => f (i+t)-f i) := by
  intro i j hij
  have he : (i+t,f (i+t))+(j,f j)=(j+t,f (j+t))+(i,f i) := by
    apply Prod.ext
    · change (i+t)+j=(j+t)+i
      abel
    · change f (i+t)+f j=f (j+t)+f i
      exact sub_eq_sub_iff_add_eq_add.mp hij
  rcases pair_sum_unique hB3 (hf (i+t)) (hf j) (hf (j+t)) (hf i) he with e | e
  · exact add_right_cancel (congrArg Prod.fst e.1)
  · have h : i+t=i := congrArg Prod.fst e.1
    exact (ht (add_left_cancel (show i+t=i+0 by simpa using h))).elim

omit [DecidableEq B] [DecidableEq C] in
theorem card_le_torsion [Fintype B] [Finite C] {A : Finset (B × C)} (hB3 : IsB3 A)
    (f : B → C) (hf : ∀ i, (i,f i) ∈ A) {n : ℕ}
    (hc : ∀ i, n • f i=n • f 0) {t : B} (ht : t≠0) :
    Fintype.card B ≤ Nat.card (torsion C n) := by
  classical
  let d : B → torsion C n := fun i => ⟨f (i+t)-f i, by
    change n • (f (i+t)-f i)=0
    rw [smul_sub,hc (i+t),hc i,sub_self]⟩
  have hd : Function.Injective d := fun i j h =>
    derivative_injective hB3 f hf ht (congrArg Subtype.val h)
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective d hd

end W34SidonDerivative
