prelude
import RamseyWidthPieces

namespace Erdos77Modular

open Erdos77AdaptiveTwins (sumN Clique bounded_width_moment)

def singleton : Block where
  V := Unit
  edge := fun _ _ => false
  mass := fun s => if s () then 1 else 0
  empty := rfl
  bounded := by intro s;cases s ();decide;decide

/-- Start from singletons and repeatedly substitute arbitrary previously
constructed graphs into a symmetric quotient of at most 2^d vertices.
The sizes, colors, shapes, and depth of the quotients may all vary. -/
inductive WidthGraph (d : Nat) : Block→Prop where
  | atom : WidthGraph d singleton
  | form (n : Nat) (B : Fin n→Block) (H : Fin n→Fin n→Bool) (width : n≤2^d)
      (symmetric : ∀i j,H i j=H j i) (built : ∀i,WidthGraph d (B i)) :
      WidthGraph d (join n B H)

private theorem congr_sum (n : Nat) (f g : Nat→Nat) (h : ∀i,i<n → f i=g i) : sumN n f=sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN,sumN,ih (fun i hi => h i (by omega)),h n (by omega)]

private theorem fn_moment {n : Nat} (d W : Nat) (f : Fin n→Nat) (width:n≤2^d)
    (each:∀i,f i≤W) (pair:∀i j,i≠j → f i+f j≤W) : fnSum n (fun i => f i^d)≤W^d := by
  let F (i : Nat) := if h:i<n then f ⟨i,h⟩ else 0
  have bound:=bounded_width_moment n d W F width
    (fun i hi => by simpa [F,hi] using each ⟨i,hi⟩)
    (fun i hi j hj ne => by
      have diff:(⟨i,hi⟩ : Fin n)≠⟨j,hj⟩:=fun h => ne (congrArg Fin.val h)
      simpa [F,hi,hj] using pair _ _ diff)
  have eq:fnSum n (fun i => f i^d)=sumN n (fun i => F i^d) := by
    apply congr_sum
    intro i hi
    simp [F,hi]
  rw [eq]
  exact bound

private theorem singleton_positive (c : Bool) : 0<maxSize singleton c := by
  have cap:=max_cap singleton c (fun _ => true) (by
    intro x y ne
    cases x;cases y;exact (ne rfl).elim)
  exact cap

/-- Polynomial Erdős-Hajnal bound for every explicitly constructed
bounded-width modular decomposition, with actual red and blue maxima. -/
theorem modular_order {d : Nat} {G : Block} (built : WidthGraph d G) :
    order G≤(maxSize G true*maxSize G false)^d := by
  induction built with
  | atom =>
    exact Nat.pow_pos (Nat.mul_pos (singleton_positive true) (singleton_positive false))
  | form n B H width sym _ ih =>
    let r:=maxSize (join n B H) true
    let b:=maxSize (join n B H) false
    let weight (i : Fin n) := maxSize (B i) true*maxSize (B i) false
    have each (i : Fin n) : weight i≤r*b := Nat.mul_le_mul (child_bound B H i true) (child_bound B H i false)
    have pairs (i j : Fin n) (ne:i≠j) : weight i+weight j≤r*b := by
      have colored:=pair_color_bound B H sym i j ne
      cases c:H i j with
      | false =>
        rw [c] at colored
        calc
          weight i+weight j≤r*maxSize (B i) false+r*maxSize (B j) false :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (child_bound B H i true)) (Nat.mul_le_mul_right _ (child_bound B H j true))
          _ = r*(maxSize (B i) false+maxSize (B j) false) := (Nat.mul_add _ _ _).symm
          _ ≤r*b := Nat.mul_le_mul_left r colored
      | true =>
        rw [c] at colored
        calc
          weight i+weight j≤maxSize (B i) true*b+maxSize (B j) true*b :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (child_bound B H i false)) (Nat.mul_le_mul_left _ (child_bound B H j false))
          _ = (maxSize (B i) true+maxSize (B j) true)*b := (Nat.add_mul _ _ _).symm
          _ ≤r*b := Nat.mul_le_mul_right b colored
    calc
      order (join n B H)=fnSum n (fun i => order (B i)) := rfl
      _ ≤ fnSum n (fun i => weight i^d) := fnSum_mono _ _ ih
      _ ≤ (r*b)^d := fn_moment d (r*b) weight width each pairs

/-- Bounded-arity graph substitution gives polynomial order in the
final monochromatic clique caps regardless of how many times it is used. -/
theorem modular_capped_order {d : Nat} {G : Block} (built : WidthGraph d G) (r b : Nat)
    (red : Cap G true r) (blue : Cap G false b) : order G≤(r*b)^d := by
  obtain ⟨S,sm,sz⟩:=max_attained G true
  obtain ⟨T,tm,tz⟩:=max_attained G false
  have rc:=red S sm
  have bc:=blue T tm
  rw [sz] at rc
  rw [tz] at bc
  exact Nat.le_trans (modular_order built) (Nat.pow_le_pow_left (Nat.mul_le_mul rc bc) d)

end Erdos77Modular

#print axioms Erdos77Modular.modular_order
#print axioms Erdos77Modular.modular_capped_order
