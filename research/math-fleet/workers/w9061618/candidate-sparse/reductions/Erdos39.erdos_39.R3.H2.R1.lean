import OMAReductions.R_Erdos39_erdos_39_R3

/-!
# Sparse finite windows for the integer Erdős 39 criterion

One common exponent schedule tends to infinity. On each finite horizon, only
one counting inequality is required per point 2^(j²); the Sidon sets themselves
may vary by horizon. From these profiles H1 extracts a limiting set. An estimate
at degree 2k at the previous grid point absorbs the entire gap to the next
point, so every intervening cutoff satisfies the degree-k estimate. Earlier
reductions of the root use compactness for a real envelope or dyadic blocks.
This criterion concerns its integer child R3.H2.
-/

-- Credit: @tharunekam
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

namespace OMA.R_Erdos39_erdos_39_R3_H2_R1

def H1 : Prop :=
  ∀ f : ℕ → ℕ → Bool, ∃ a : ℕ → Bool, ∀ width cutoff : ℕ,
    ∃ m : ℕ, cutoff ≤ m ∧ ∀ j : ℕ, j < width → f m j = a j

def H2 : Prop :=
  ∃ d : ℕ → ℕ, (∀ k : ℕ, ∃ J : ℕ, ∀ j : ℕ, J ≤ j → k ≤ d j) ∧
    ∀ m : ℕ, ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ IsSidon (S : Set ℕ) ∧
      ∀ j : ℕ, 2^(j*j) ≤ m → 2 < d j →
        (2^(j*j))^(d j-2) ≤ (Set.Icc 1 (2^(j*j)) ∩ (S : Set ℕ)).ncard^(2*d j)

theorem main : H1 → H2 → OMA.R_Erdos39_erdos_39_R3.H2 := by
  intro compact finite
  classical
  obtain ⟨d, grows, finite⟩ := finite
  let sets := fun m => Classical.choose (finite m)
  let f := fun (m t : ℕ) => decide (t ∈ sets m)
  obtain ⟨pattern, agree⟩ := compact f
  let A : Set ℕ := {t | pattern t = true}
  have same (m t : ℕ) (h : f m t = pattern t) : t ∈ sets m ↔ t ∈ A := by
    change t ∈ sets m ↔ pattern t = true
    rw [← h]
    change t ∈ sets m ↔ decide (t ∈ sets m) = true
    simp
  have hs : IsSidon A := by
    intro a ha b hb c hc d hd eq
    let W := a+b+c+d+1
    obtain ⟨m, _, hm⟩ := agree W 0
    exact (Classical.choose_spec (finite m)).2.1 _ ((same m a (hm a (by dsimp [W]; omega))).2 ha)
      _ ((same m b (hm b (by dsimp [W]; omega))).2 hb)
      _ ((same m c (hm c (by dsimp [W]; omega))).2 hc)
      _ ((same m d (hm d (by dsimp [W]; omega))).2 hd) eq
  let D (N : ℕ) := (Set.Icc 1 N ∩ A).ncard
  have sampled (j : ℕ) (pos : 2 < d j) :
      ((2 : Nat) ^ (j*j))^(d j-2) ≤ D ((2 : Nat) ^ (j*j))^(2*d j) := by
    let N := ((2 : Nat)^(j*j))
    obtain ⟨m, hm, ha⟩ := agree (N+1) N
    have eqs : (Set.Icc 1 N) ∩ (sets m : Set ℕ) = (Set.Icc 1 N) ∩ A := by
      ext t
      constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).1 h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, (same m t (ha t (by have := hi.2; omega))).2 h⟩
    change N^(d j-2) ≤ (Set.Icc 1 N ∩ A).ncard^(2*d j)
    rw [← eqs]
    exact (Classical.choose_spec (finite m)).2.2 j hm pos
  have mono (a b : ℕ) (le : a≤b) : D a≤D b := by
    apply Set.ncard_le_ncard (s:=Set.Icc 1 a ∩ A) (t:=Set.Icc 1 b ∩ A)
    · intro x hx
      exact ⟨⟨hx.1.1,hx.1.2.trans le⟩,hx.2⟩
    · exact (Set.finite_Icc _ _).subset Set.inter_subset_left
  have bounds := DenseSidon.Sparse.all_cutoffs_of_squares D mono (by
    intro k hk
    obtain ⟨J,large⟩ := grows k
    refine ⟨J,?_⟩
    intro j hj
    have incl := large j hj
    exact DenseSidon.Sparse.lower_degree (D:=D) (N:=((2 : Nat)^(j*j)))
      (Nat.pow_pos (by decide : 0<2)) hk incl (sampled j (by omega)))
  refine ⟨A, ?_, hs, ?_⟩
  · intro hfin
    obtain ⟨threshold, atThree⟩ := bounds 3 (by decide)
    let K := A.ncard ^ 6
    let N := max threshold (K+1)
    have hK : K+1 ≤ N := le_max_right _ _
    have hb := atThree N (show threshold ≤ N from le_max_left _ _)
    have hcard : ((Set.Icc 1 N) ∩ A).ncard ≤ A.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right hfin
    have hc : ((Set.Icc 1 N) ∩ A).ncard ^ 6 ≤ K := Nat.pow_le_pow_left hcard 6
    have hn : N ≤ ((Set.Icc 1 N) ∩ A).ncard ^ 6 := by simpa [D] using hb
    omega
  · intro k hk
    obtain ⟨T,hT⟩ := bounds k hk
    exact ⟨1,T,fun N hn => by simpa [D] using hT N hn⟩

end OMA.R_Erdos39_erdos_39_R3_H2_R1
