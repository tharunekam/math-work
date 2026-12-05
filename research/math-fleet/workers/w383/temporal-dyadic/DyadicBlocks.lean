import Mathlib
import DyadicAnd

namespace Rule30DyadicAnd

def Small (S : Nat → Int) : Prop :=
  ∀ q : Nat, 0<q → ∃ n₀ : Nat, ∀n, n₀≤n → (q:Int)*|S n|≤(n:Int)

def SmallBlocks (A : Nat → Nat → Int) : Prop :=
  ∀q : Nat, 0<q → ∃k₀ : Nat, ∀k, k₀≤k → ∀r, r≤2^k →
    (q:Int)*|A k r|≤((2^k:Nat):Int)

private theorem grows (k : Nat) : k<2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem cover_from (k n : Nat) (large : 2^k≤n) :
    ∃l : Nat, 2^(k+l)≤n ∧ n<2^(k+l)+2^(k+l) := by
  induction n with
  | zero => have e:=grows k; omega
  | succ n ih =>
    by_cases old : 2^k≤n
    · obtain ⟨l,lo,hi⟩:=ih old
      by_cases within : n+1<2^(k+l)+2^(k+l)
      · exact ⟨l,by omega,within⟩
      · refine ⟨l+1,?_,?_⟩ <;>
          rw [show k+(l+1)=k+l+1 by omega,Nat.pow_succ] <;> omega
    · refine ⟨0,?_,?_⟩ <;> simp only [Nat.add_zero] <;> omega

/-- A complete dyadic criterion including partial upper-half blocks. -/
theorem small_iff_blocks (S : Nat → Int) (A : Nat → Nat → Int)
    (blocks : ∀k r : Nat, r≤2^k → S (2^k+r)=S (2^k)+A k r) :
    Small S ↔ SmallBlocks A := by
  constructor
  · intro decay q hq
    obtain ⟨n₀,h⟩:=decay (3*q) (by omega)
    refine ⟨n₀,?_⟩
    intro k big r hr
    let n : Nat:=2^k
    have large : n₀≤n := by have z:=grows k; dsimp [n]; omega
    have a:=h (n+r) (by omega)
    have b:=h n large
    have e : A k r=S (n+r)-S n := by have z:=blocks k r hr; dsimp [n]; omega
    have tri : |A k r|≤|S (n+r)|+|S n| := by
      rw [e]
      simpa using (abs_sub_le (S (n+r)) 0 (S n))
    have weighted:=mul_le_mul_of_nonneg_left tri (show (0:Int)≤(q:Int) by positivity)
    change (q:Int)*|A k r|≤(n:Int)
    have le : (r:Int)≤(n:Int) := by exact_mod_cast hr
    push_cast at a b
    nlinarith
  · intro uniform q hq
    obtain ⟨k₀,h⟩:=uniform (4*q) (by omega)
    let Q : Int:=4*(q:Int)
    let E : Int:=Q*|S (2^k₀)|
    have qpos : 0≤Q := by dsimp [Q]; positivity
    have cap (k : Nat) (hk : k₀≤k) (r : Nat) (hr : r≤2^k) :
        Q*|A k r|≤((2^k:Nat):Int) := by
      simpa [Q] using h k hk r hr
    have powers (l : Nat) :
        Q*|S (2^(k₀+l))|≤E+((2^(k₀+l):Nat):Int) := by
      induction l with
      | zero =>
        simp only [Nat.add_zero]
        have pos : (0:Int)≤((2^k₀:Nat):Int) := by positivity
        change E≤E+((2^k₀:Nat):Int)
        omega
      | succ l ih =>
        let b : Nat:=2^(k₀+l)
        have bound:=cap (k₀+l) (by omega) b (by exact Nat.le_refl _)
        have eq : 2^(k₀+(l+1))=b+b := by
          rw [show k₀+(l+1)=k₀+l+1 by omega,Nat.pow_succ,Nat.mul_two]
        rw [eq,blocks (k₀+l) b (Nat.le_refl _)]
        have tri:=mul_le_mul_of_nonneg_left (abs_add_le (S b) (A (k₀+l) b)) qpos
        change Q*|S b|≤E+(b:Int) at ih
        change Q*|A (k₀+l) b|≤(b:Int) at bound
        change Q*|S b+A (k₀+l) b|≤E+((b+b:Nat):Int)
        rw [Int.ofNat_add]
        nlinarith
    refine ⟨max (2^k₀) E.toNat,?_⟩
    intro n hn
    have large : 2^k₀≤n := by omega
    have nE : E≤(n:Int) := by omega
    obtain ⟨l,lo,hi⟩:=cover_from k₀ n large
    let k:=k₀+l
    let b : Nat:=2^k
    let r:=n-b
    have nb : b≤n := lo
    have nr : r≤b := by dsimp [r,b,k]; omega
    have br : b+r=n := by dsimp [r]; omega
    have hh:=powers l
    have rr:=cap k (by dsimp [k]; omega) r nr
    have eq : S n=S b+A k r := by
      have z:=blocks k r nr
      change S (b+r)=S b+A k r at z
      rwa [br] at z
    have tri:=mul_le_mul_of_nonneg_left (abs_add_le (S b) (A k r)) qpos
    have tn : (b:Int)≤(n:Int) := by exact_mod_cast nb
    change Q*|S b|≤E+(b:Int) at hh
    change Q*|A k r|≤(b:Int) at rr
    rw [eq]
    dsimp [Q] at tri hh rr
    nlinarith

def blockValue (x : Orbit) (k r : Nat) :=
  sum (fun i=>if gate x k i 0 then -sign (x i 0) else sign (x i 0)) r

theorem small_iff_motif_blocks (x : Orbit) (initial : Seed x) (law : Law x) :
    Small (sum (fun i=>sign (x i 0))) ↔ SmallBlocks (blockValue x) :=
  small_iff_blocks _ _ (signed_half_block x initial law)

end Rule30DyadicAnd
#print axioms Rule30DyadicAnd.small_iff_blocks
#print axioms Rule30DyadicAnd.small_iff_motif_blocks
