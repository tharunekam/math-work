import ThreeFallingNumbers
import TopBinomial

namespace MO121687.ThreeFalling
open Finset ThreeCertificate

private theorem fallFour_sum (x : ℕ) (f : ℕ → ℕ) :
    fallFour x f = ∑ i ∈ range 5, f i*x.descFactorial i := by
  simp [fallFour,Finset.sum_range_succ,Nat.descFactorial_succ]
  ring

private theorem move_choose (r i k : ℕ) :
    r.descFactorial i*(r-i).choose k = r.choose k*(r-k).descFactorial i := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  rw [mul_assoc, TopHinge.disjoint_choose r i k]
  ac_rfl

/-- Shift the two losses past the two donor binomials. The zero convention
is built into each falling factorial; only the polynomial's degree matters. -/
private theorem shift_pair (r i b k j : ℕ) (h : i+b≤r) :
    r.descFactorial (i+b)*((r-i-b).choose k*(r-i-b-k+b).choose j) =
      (r.choose k*(r-k).choose j)*((r-k-j).descFactorial i*(r-k-i).descFactorial b) := by
  have hfirst : (r-i-b).choose k*(r-i-b-k+b).choose j =
      (r-i-b).choose k*(r-i-k).choose j := by
    by_cases hk : k≤r-i-b
    · rw [show r-i-b-k+b=r-i-k by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega : r-i-b<k)]; simp
  rw [hfirst]
  have hsplit := Nat.descFactorial_mul_descFactorial (n:=r) (k:=i) (m:=i+b) (by omega)
  rw [show i+b-i=b by omega] at hsplit
  calc
    _ = r.descFactorial i*((r-i).descFactorial b*(r-i-b).choose k)*(r-i-k).choose j := by
      rw [← hsplit]; ac_rfl
    _ = (r.descFactorial i*(r-i).choose k)*(r-i-k).choose j*(r-i-k).descFactorial b := by
      rw [move_choose]; ac_rfl
    _ = (r.choose k*((r-k).descFactorial i*(r-k-i).choose j))*(r-k-i).descFactorial b := by
      rw [move_choose,show r-i-k=r-k-i by omega]; ac_rfl
    _ = _ := by rw [move_choose]; ac_rfl

private theorem scaled_pair (r i b k j : ℕ) (hr : 8≤r) (hi : i<5) (hb : b<5) :
    r.descFactorial 8*((r-i-b).choose k*(r-i-b-k+b).choose j) =
      (r.choose k*(r-k).choose j)*
        ((r-k-j).descFactorial i*(r-k-i).descFactorial b*(r-i-b).descFactorial (8-i-b)) := by
  have hsplit := Nat.descFactorial_mul_descFactorial (n:=r) (k:=i+b) (m:=8) (by omega)
  rw [show r-(i+b)=r-i-b by omega,show 8-(i+b)=8-i-b by omega] at hsplit
  calc
    _ = (r-i-b).descFactorial (8-i-b)*
        (r.descFactorial (i+b)*((r-i-b).choose k*(r-i-b-k+b).choose j)) := by
      rw [← hsplit]; ac_rfl
    _ = _ := by rw [shift_pair r i b k j (by omega)]; ac_rfl

private theorem scaled_sum (r k j : ℕ) (w : Array ℕ) (hr : 8≤r) :
    r.descFactorial 8*(∑ i ∈ range 5, ∑ b ∈ range 5,
      weight w i b*(r-i-b).choose k*(r-i-b-k+b).choose j) =
    (r.choose k*(r-k).choose j)*fallFour (r-k-j) (fun i =>
      fallFour (r-k-i) (fun b=>weight w i b*(r-i-b).descFactorial (8-i-b))) := by
  simp only [fallFour_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro b hb
  calc
    _ = weight w i b*(r.descFactorial 8*((r-i-b).choose k*(r-i-b-k+b).choose j)) := by ac_rfl
    _ = _ := by rw [scaled_pair r i b k j hr (mem_range.mp hi) (mem_range.mp hb)]; ac_rfl

set_option maxHeartbeats 800000 in
private theorem coefficient_of_fast {n D k j : ℕ} {w : Array ℕ} (hn : 5≤n)
    (hk : k≤degree n) (hj : j≤degree n-k) (h : fastRight n w k j≤fastLeft n D k j) :
    rightCoeff n w k j≤leftCoeff n D k j := by
  let r := degree n
  have hr : 8≤r := by dsimp [r,degree]; omega
  let donor := r.choose k*(r-k).choose j
  let scale := donor*n^(r-k-j)
  have hp : n^r = n^(r-k-j)*n^(k+j) := by
    rw [← pow_add]
    congr 1
    dsimp [r]; omega
  have hl : r.descFactorial 8*leftCoeff n D k j=scale*fastLeft n D k j := by
    dsimp [leftCoeff,scale,donor,fastLeft,r]
    simp only [CertifiedChoose.choose_eq]
    ac_rfl
  have hs := scaled_sum r k j w hr
  have hR : r.descFactorial 8*rightCoeff n w k j = scale*fastRight n w k j := by
    let S := ∑ i ∈ range 5, ∑ b ∈ range 5, weight w i b*(r-i-b).choose k*(r-i-b-k+b).choose j
    let T := fallFour (r-k-j) (fun i => fallFour (r-k-i) (fun b =>
      weight w i b*(r-i-b).descFactorial (8-i-b)))
    change r.descFactorial 8*S=donor*T at hs
    simp only [rightCoeff,CertifiedChoose.choose_eq]
    change r.descFactorial 8*(n^r*S)=(donor*n^(r-k-j))*(n^(k+j)*T)
    calc
      _ = n^r*(r.descFactorial 8*S) := by ac_rfl
      _ = (n^(r-k-j)*n^(k+j))*(donor*T) := congrArg₂ (·*·) hp hs
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left (c:=r.descFactorial 8)
    (hR.le.trans ((Nat.mul_le_mul_left scale h).trans hl.symm.le)) (Nat.descFactorial_pos.mpr hr)

theorem check_implies_original {n D : ℕ} {w : Array ℕ} (hn : 5≤n) (h : check n D w=true) :
    ThreeCertificate.check n D w=true := by
  apply ThreeCertificate.check_of_rows
  intro k hk
  have hrow := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mpr
  intro j hj
  apply decide_eq_true
  exact coefficient_of_fast hn hk (by have := List.mem_range.mp hj; omega)
    (of_decide_eq_true (List.all_eq_true.mp hrow j hj))

end MO121687.ThreeFalling

#print axioms MO121687.ThreeFalling.check_implies_original
