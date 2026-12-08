prelude
import lemmas.SunDyadicDenseGrid
import lemmas.SunDyadicEnergy
import lemmas.SunDyadicOrdered
import lemmas.SunDyadicExponent
import Init.Data.List.Nat.Range
import Init.Data.List.Pairwise
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Int.Pow
import Init.Omega

/-! The integer image of the dense congruence rectangle in a dyadic
interval. A code for ordered collisions bounds the sum of squared
multiplicities of the translated norms. -/
namespace SunDyadicCount
open SunDyadicDenseGrid

/-- Round the coordinate bound 2√X up to a binary box. -/
theorem box (X : Nat) (pos : 0 < X.sqrt) :
    ∃ k, 2*X.sqrt ≤ 2^k ∧ 4^k ≤ 16*X ∧ k+1 ≤ X.log2+4 := by
  let L := X.sqrt
  have hL : L^2 ≤ X := by simpa only [Nat.pow_two] using Nat.sqrt_le X
  have le : L ≤ X := by
    have hh := Nat.mul_le_mul_left L (show 1 ≤ L from pos)
    rw [Nat.mul_one] at hh
    exact Nat.le_trans hh (by simpa only [Nat.pow_two] using hL)
  have zero : X ≠ 0 := by omega
  have ra := Nat.log2_self_le (show L ≠ 0 by omega)
  have lg := (Nat.le_log2 zero).mpr (Nat.le_trans ra le)
  have big : L < 2^(L.log2+1) := Nat.lt_log2_self
  refine ⟨L.log2+2, ?_, ?_, by omega⟩
  · rw [show L.log2+2=(L.log2+1)+1 by omega, Nat.pow_succ]
    omega
  · have s := Nat.pow_le_pow_left ra 2
    have bound : 4^L.log2 ≤ X := by
      have id : (2^L.log2)^2 = 4^L.log2 := by
        rw [← Nat.pow_mul,Nat.mul_comm L.log2 2,Nat.pow_mul]
      rw [id] at s
      exact Nat.le_trans s hL
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right 16 bound) (Nat.le_of_eq (Nat.mul_comm ..))

private theorem code_bound {X P k : Nat} (count : P ≤ X) (four : 4^k ≤ 16*X)
    (log : k+1 ≤ X.log2+4) : P+16*(k+1)*4^k ≤ 512*X*(X.log2+4) := by
  let H := X.log2+4
  have prod := Nat.mul_le_mul (Nat.mul_le_mul_left 16 log) four
  change 16*(k+1)*4^k ≤ (16*H)*(16*X) at prod
  have eq : (16*H)*(16*X) = 256*(X*H) := by
    change (16*H)*(16*X) = (16*16)*(X*H)
    ac_rfl
  rw [eq] at prod
  have grow : X ≤ X*H := by
    have h : 1 ≤ H := by dsimp [H]; omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left X h
  change _ ≤ 512*X*H
  rw [Nat.mul_assoc 512 X H]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans count grow) prod) (by omega)

/-- The increasing list has one entry per attained value. Each entry
retains coordinates in both of the originally prescribed classes. -/
theorem dense_values (T X G a b : Nat) (hG : 0<G) (hX : 16≤X)
    (large : 8*(T+2)≤X) (room : 16*G≤X.sqrt) :
    ∃ xs : List Nat, xs.Pairwise (· < ·) ∧
      X ≤ xs.length*(2^33)*G^4*(X.log2+4) ∧
      ∀ n ∈ xs, X<n ∧ n<2*X ∧
        ∃ x y : Nat, x%G=a%G ∧ y%G=b%G ∧ n=T+x^2+y^2 := by
  let A := longCount X G
  let B := shortCount X G
  let P := A*B
  let x := fun i => longCoord X G a (i/B)
  let y := fun i => shortCoord G b (i%B)
  let v := fun i => T+(x i^2+y i^2)
  have bp : 0<B :=
    (Nat.le_div_iff_mul_le (show 0<4*G by omega)).mpr (by simp; omega)
  have ij (i : Nat) (hi : i<P) : i/B<A ∧ i%B<B :=
    ⟨(Nat.div_lt_iff_lt_mul bp).mpr hi, Nat.mod_lt _ bp⟩
  have interval (i : Nat) (hi : i<P) : X<v i ∧ v i<2*X := by
    simpa only [v,x,y,Nat.add_assoc] using
      dense_grid T X G a b _ _ hG large (ij i hi).1 (ij i hi).2
  have small : P ≤ X :=
    Nat.le_trans (Nat.mul_le_mul (Nat.div_le_self X.sqrt (16*G))
      (Nat.div_le_self X.sqrt (4*G))) (Nat.sqrt_le X)
  obtain ⟨k,scale,four,log⟩ := box X (by omega)
  have bounds (i : Nat) (hi : i<P) : x i ≤ 2^k ∧ y i ≤ 2^k :=
    ⟨Nat.le_trans (long_bounds X G a _ hG (ij i hi).1).2.2 scale,
      Nat.le_trans (short_bounds X G b _ hG (ij i hi).2).2 scale⟩
  have inject (i : Nat) (_ : i<P) (j : Nat) (_ : j<P) (hx : x i=x j) (hy : y i=y j) :
      i=j := by
    have eq := coordinate_pair_injective X G a b hG (Prod.ext hx hy)
    calc i = B*(i/B)+i%B := (Nat.div_add_mod i B).symm
         _ = B*(j/B)+j%B := by rw [eq.1,eq.2]
         _ = j := Nat.div_add_mod j B
  obtain ⟨code,short,unique⟩ := SunDyadicOrdered.bounded_code x y bounds inject
  let ps := List.range P
  let hit := fun n => ps.any (fun i => v i == n)
  let xs := (List.range (2*X)).filter hit
  have appears (i : Nat) (hi : i∈ps) : v i ∈ xs :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (interval i (List.mem_range.mp hi)).2,
      List.any_eq_true.mpr ⟨i,hi,beq_self_eq_true _⟩⟩
  have sorted : xs.Pairwise (·<·) := List.pairwise_lt_range.filter _
  have count := SunDyadicEnergy.image_bound ps v xs (P+16*(k+1)*4^k)
    List.nodup_range (sorted.imp (fun h => Nat.ne_of_lt h)) appears code
    (fun i hi j hj hv => short i (List.mem_range.mp hi) j (List.mem_range.mp hj)
      (Nat.add_left_cancel hv))
    (fun i hi j hj z hz w hw hv hv' eq =>
      unique i (List.mem_range.mp hi) j (List.mem_range.mp hj) z (List.mem_range.mp hz)
        w (List.mem_range.mp hw) (Nat.add_left_cancel hv) (Nat.add_left_cancel hv') eq)
  have energy : P^2 ≤ xs.length*(P+16*(k+1)*4^k) := by
    simpa only [ps,List.length_range] using count
  have lower := SunDyadicExponent.energy_to_values X G P xs.length _ (by omega)
    (dense_card X G hG room) energy (code_bound small four log)
  refine ⟨xs,sorted,lower,?_⟩
  intro n hn
  obtain ⟨i,hi,hv⟩ := List.any_eq_true.mp (List.mem_filter.mp hn).2
  have eq : v i = n := beq_iff_eq.mp hv
  subst n
  exact ⟨(interval i (List.mem_range.mp hi)).1,(interval i (List.mem_range.mp hi)).2,
    x i,y i,long_residue ..,short_residue ..,Nat.add_assoc .. |>.symm⟩

#print axioms box
#print axioms dense_values
end SunDyadicCount
