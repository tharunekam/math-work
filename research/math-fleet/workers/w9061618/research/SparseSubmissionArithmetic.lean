prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace DenseSidon.Sparse


theorem grid_strict (j : Nat) : ((2 : Nat)^(j*j))<((2 : Nat)^((j+1)*(j+1))) := by
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

theorem grid_window {N s : Nat} (enough : ((2 : Nat)^(s*s))≤N) :
    ∃ j, s≤j ∧ ((2 : Nat)^(j*j))≤N ∧ N<((2 : Nat)^((j+1)*(j+1))) := by
  have loop (q : Nat) :
      ∃ j, s≤j ∧ ((2 : Nat)^(j*j))≤((2 : Nat)^(s*s))+q ∧ ((2 : Nat)^(s*s))+q<((2 : Nat)^((j+1)*(j+1))) := by
    induction q with
    | zero => exact ⟨s,Nat.le_refl _,Nat.le_refl _,grid_strict s⟩
    | succ q ih =>
      obtain ⟨j,hj,lo,hi⟩ := ih
      by_cases stay : ((2 : Nat)^(s*s))+(q+1)<((2 : Nat)^((j+1)*(j+1)))
      · exact ⟨j,hj,by omega,stay⟩
      · have := grid_strict (j+1)
        exact ⟨j+1,by omega,by omega,by omega⟩
  have eq : ((2 : Nat)^(s*s))+(N-((2 : Nat)^(s*s)))=N := by omega
  simpa only [eq] using loop (N-((2 : Nat)^(s*s)))

/-- Crossing even the entire multiplicative gap 2^(2j+1) costs just one
numerator degree once j is large compared with the target exponent. -/
theorem grid_absorb {j k : Nat} (hk : 2<k) (room : 3*k≤j) :
    ((2 : Nat) ^ ((j+1)*(j+1)))^(k-2) ≤ ((2 : Nat) ^ (j*j))^(k-1) := by
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have slack := Nat.mul_le_mul_right j (show 3*(k-2)≤j by omega)
  have rem := Nat.mul_le_mul_left (k-2) (show 1≤j by omega)
  have eq : k-1=(k-2)+1 := by omega
  rw [eq,Nat.mul_add,Nat.mul_one]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_comm (k-2) j] at *
  omega

/-- A local implication valid for each finite profile. -/
theorem interpolate {D : Nat → Nat} {k j N : Nat} (hk : 2<k) (space : 3*k≤j)
    (below : N≤((2 : Nat)^((j+1)*(j+1)))) (count : D ((2 : Nat) ^ (j*j))≤D N)
    (strong : ((2 : Nat) ^ (j*j))^(2*k-2)≤D ((2 : Nat) ^ (j*j))^(2*(2*k))) :
    N^(k-2)≤D N^(2*k) := by
  have raised : (((2 : Nat) ^ (j*j))^(k-1))^2≤(D ((2 : Nat) ^ (j*j))^(2*k))^2 := by
    rw [←Nat.pow_mul ((2 : Nat) ^ (j*j)) (k-1) 2,←Nat.pow_mul (D ((2 : Nat) ^ (j*j))) (2*k) 2]
    simpa only [show (k-1)*2=2*k-2 by omega,show (2*k)*2=2*(2*k) by omega] using strong
  have base : ((2 : Nat) ^ (j*j))^(k-1)≤D ((2 : Nat) ^ (j*j))^(2*k) :=
    Nat.le_of_not_gt (fun h => (Nat.not_lt_of_ge raised) (Nat.pow_lt_pow_left h (by decide)))
  exact Nat.le_trans (Nat.pow_le_pow_left below _) (Nat.le_trans (grid_absorb hk space)
    (Nat.le_trans base (Nat.pow_le_pow_left count _)))

/-- Checking only 2^(j²) suffices for all integer Erdős 39 exponents. -/
theorem all_cutoffs_of_squares (D : Nat → Nat) (mono : ∀ a b, a≤b → D a≤D b)
    (localBounds : ∀ k, 2<k → ∃ J, ∀ j, J≤j → ((2 : Nat) ^ (j*j))^(k-2)≤D ((2 : Nat) ^ (j*j))^(2*k)) :
    ∀ k, 2<k → ∃ T, ∀ N, T≤N → N^(k-2)≤D N^(2*k) := by
  intro k hk
  obtain ⟨J,hJ⟩ := localBounds (2*k) (by omega)
  let s := max J (3*k)
  refine ⟨((2 : Nat)^(s*s)),?_⟩
  intro N enough
  obtain ⟨j,hj,lo,hi⟩ := grid_window enough
  have jJ : J≤j := Nat.le_trans (Nat.le_max_left _ _) hj
  have jK : 3*k≤j := Nat.le_trans (Nat.le_max_right _ _) hj
  exact interpolate hk jK (Nat.le_of_lt hi) (mono _ _ lo) (hJ j jJ)


theorem lower_degree {D : Nat → Nat} {N k d : Nat} (positive : 0<N)
    (hk : 2<k) (kd : k≤d) (hd : N^(d-2)≤D N^(2*d)) : N^(k-2)≤D N^(2*k) := by
  have exp : (k-2)*d ≤ (d-2)*k := by
    have ed : d=(d-2)+2 := by omega
    have ek : k=(k-2)+2 := by omega
    calc
      (k-2)*d = (k-2)*(d-2)+(k-2)*2 := by rw [←Nat.mul_add,←ed]
      _ ≤ (d-2)*(k-2)+(d-2)*2 := by rw [Nat.mul_comm (k-2) (d-2)]; omega
      _ = (d-2)*k := by rw [←Nat.mul_add,←ek]
  have raised := Nat.pow_le_pow_left hd k
  change (N^(d-2))^k≤(D N^(2*d))^k at raised
  rw [←Nat.pow_mul,←Nat.pow_mul] at raised
  have rhs : (2*d)*k=(2*k)*d := by rw [Nat.mul_assoc,Nat.mul_comm d k,←Nat.mul_assoc]
  have kth : (N^(k-2))^d≤(D N^(2*k))^d := by
    rw [←Nat.pow_mul,←Nat.pow_mul,←rhs]
    exact Nat.le_trans (Nat.pow_le_pow_right positive exp) raised
  exact Nat.le_of_not_gt fun bad => (Nat.not_lt_of_ge kth) (Nat.pow_lt_pow_left bad (by omega))

end DenseSidon.Sparse

#print axioms DenseSidon.Sparse.all_cutoffs_of_squares
#print axioms DenseSidon.Sparse.lower_degree
