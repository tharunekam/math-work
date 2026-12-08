import MultiplicityKernel

namespace A154258.Bits.Capped
open Multiplicity

def primeBits (P K : ℕ) : ℕ := P &&& (2^(K+1)-1)

theorem from_success {P B qs n K u : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (h0 : P.testBit 0 = false) (h1 : P.testBit 1 = false) (h2 : P.testBit 2 = false)
    (cut : B<qs^2) (factors : (List.range qs).all (factorTest P B) = true)
    (labels : rows.all Core.rowTest = true) (bound : K≤B)
    (hu : u∈successes (primeBits P K) n (rows.map Prod.fst)) :
    u≤n ∧ PrimeWitness n (n-u) ∧ n-u≤K := by
  obtain ⟨mem,bit⟩ := List.mem_filter.mp hu
  simp only [primeBits,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq] at bit
  obtain ⟨le,mark,small⟩ := bit
  have good : u∈successes P n (rows.map Prod.fst) := List.mem_filter.mpr ⟨mem,by
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨le,mark⟩⟩
  obtain ⟨_,w⟩ := witness_of_bounded_residual h0 h1 h2 cut factors labels (by omega) good
  exact ⟨le,w,by omega⟩

def One (n K : ℕ) : Prop := ∃ p, PrimeWitness n p ∧ p≤K
def Two (n K : ℕ) : Prop := ∃ p q, p≠q ∧ PrimeWitness n p ∧ p≤K ∧ PrimeWitness n q ∧ q≤K
def Three (n K : ℕ) : Prop := ∃ p q r, p≠q ∧ p≠r ∧ q≠r ∧
  PrimeWitness n p ∧ p≤K ∧ PrimeWitness n q ∧ q≤K ∧ PrimeWitness n r ∧ r≤K

theorem one_of_successes {n K : ℕ} {xs : List ℕ} (len : 1≤xs.length)
    (w : ∀ u∈xs, u≤n ∧ PrimeWitness n (n-u) ∧ n-u≤K) : One n K := by
  rcases xs with _ | ⟨u,xs⟩
  · simp at len
  exact ⟨n-u,(w u (by simp)).2⟩

theorem two_of_successes {n K : ℕ} {xs : List ℕ} (len : 2≤xs.length) (nd : xs.Nodup)
    (w : ∀ u∈xs, u≤n ∧ PrimeWitness n (n-u) ∧ n-u≤K) : Two n K := by
  rcases xs with _ | ⟨u,xs⟩
  · simp at len
  rcases xs with _ | ⟨v,xs⟩
  · simp at len
  have uv : u≠v := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  obtain ⟨hu,wu,bu⟩ := w u (by simp)
  obtain ⟨hv,wv,bv⟩ := w v (by simp)
  exact ⟨n-u,n-v,by omega,wu,bu,wv,bv⟩

theorem three_of_successes {n K : ℕ} {xs : List ℕ} (len : 3≤xs.length) (nd : xs.Nodup)
    (w : ∀ u∈xs, u≤n ∧ PrimeWitness n (n-u) ∧ n-u≤K) : Three n K := by
  rcases xs with _ | ⟨u,xs⟩
  · simp at len
  rcases xs with _ | ⟨v,xs⟩
  · simp at len
  rcases xs with _ | ⟨z,xs⟩
  · simp at len
  have first := (List.nodup_cons.mp nd).1
  have second := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  have uv : u≠v := fun e => first (by simp [e])
  have uz : u≠z := fun e => first (by simp [e])
  have vz : v≠z := fun e => second (by simp [e])
  obtain ⟨hu,wu,bu⟩ := w u (by simp)
  obtain ⟨hv,wv,bv⟩ := w v (by simp)
  obtain ⟨hz,wz,bz⟩ := w z (by simp)
  exact ⟨n-u,n-v,n-z,by omega,by omega,by omega,wu,bu,wv,bv,wz,bz⟩

#print axioms from_success
end A154258.Bits.Capped
