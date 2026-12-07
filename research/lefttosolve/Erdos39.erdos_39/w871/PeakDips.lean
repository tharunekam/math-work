prelude
import SidonGapCount
import PeakPrefix
import Init.Data.List.Range
import Init.Data.List.Pairwise

namespace Erdos39.PeakDips
open PeakExtension PeakSequence PeakPrefix

/-- The union of the actual stages in the prime-ruler peak construction. -/
def union (many : ManyPrimes) (s : Stage) (x : Nat) : Prop := ∃ n, (stage many s n).marks x

private theorem prime_spec (many : ManyPrimes) (s : Stage) :
    s.cap+2<primeAt many s ∧ PrimeOrderKernel.PrimeDivisors (primeAt many s) :=
  Classical.choose_spec (many (s.cap+2))

private theorem base_gt {p : Nat} (hp : 2<p) : p<base p := by
  have h := Nat.mul_le_mul_left (2*p) (show 1≤p by omega)
  unfold base; rw [Nat.mul_one] at h; omega

private theorem cap_succ (many : ManyPrimes) (s : Stage) (n : Nat) :
    (stage many s n).cap<(stage many s (n+1)).cap := by
  have hp := prime_spec many (stage many s n)
  have hb := base_gt (p:=primeAt many (stage many s n)) (by omega)
  change _ < 2*base (primeAt many (stage many s n))
  omega

private theorem cap_mono (many : ManyPrimes) (s : Stage) {a b : Nat} (h : a≤b) :
    (stage many s a).cap≤(stage many s b).cap := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · subst a; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (cap_succ many s b))

private theorem cap_grows (many : ManyPrimes) (s : Stage) (n : Nat) : n≤(stage many s n).cap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := cap_succ many s n; omega

private theorem nested (many : ManyPrimes) (s : Stage) {n k x : Nat} (hn : n≤k)
    (hx : (stage many s n).marks x) : (stage many s k).marks x := by
  induction k with
  | zero =>
    have eq : n=0 := by omega
    rwa [eq] at hx
  | succ k ih =>
    by_cases he : n=k+1
    · rwa [he] at hx
    · exact Or.inl (ih (by omega))

private theorem before_cap (many : ManyPrimes) (s : Stage) {n m x : Nat} (hn : n≤m)
    (hc : x<(stage many s n).cap) (hx : (stage many s m).marks x) : (stage many s n).marks x := by
  induction m with
  | zero =>
    have eq : n=0 := by omega
    subst n
    exact hx
  | succ m ih =>
    by_cases he : n=m+1
    · subst n; exact hx
    · rcases hx with prev|⟨i,hi,hx⟩
      · exact ih (by omega) prev
      · have h₁ := cap_mono many s (show n≤m by omega)
        have h₂ := prime_spec many (stage many s m)
        have h₃ := base_gt (p:=primeAt many (stage many s m)) (by omega)
        have h₄ := (point_bounds hi).1
        omega

theorem ruler (many : ManyPrimes) (s : Stage) : Ruler (union many s) := by
  intro a b u v ha hb hu hv hab huv he
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  let m := i+j+k+l
  exact (stage many s m).ruler (nested many s (k:=m) (by dsimp [m]; omega) hi)
    (nested many s (k:=m) (by dsimp [m]; omega) hj)
    (nested many s (k:=m) (by dsimp [m]; omega) hk)
    (nested many s (k:=m) (by dsimp [m]; omega) hl) hab huv he

/-- Just below the next prime block, all marks of the final union come
from the preceding stage and in particular are smaller than p. -/
theorem before_prime_block (many : ManyPrimes) (s : Stage) (n x : Nat)
    (hc : x<base (primeAt many (stage many s n))) :
    union many s x ↔ (stage many s n).marks x := by
  refine ⟨?_,fun h => ⟨n,h⟩⟩
  rintro ⟨m,hm⟩
  by_cases h : m≤n
  · exact nested many s h hm
  · have hcap : x<(stage many s (n+1)).cap := by
      change x<2*base (primeAt many (stage many s n))
      omega
    rcases before_cap many s (n:=n+1) (m:=m) (by omega) hcap hm with prev|⟨i,hi,hx⟩
    · exact prev
    · have := (point_bounds hi).1; omega

private theorem range_nodup (a n : Nat) : (List.range' a n).Nodup := by
  induction n generalizing a with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨fun hx => ?_,ih _⟩
    obtain ⟨t,_,ht⟩ := List.mem_range'.mp hx
    omega

/-- Enumerate all marks below a cutoff, without requiring decidability of
the infinite set's membership as an input. -/
noncomputable def prefixList (A : Nat → Prop) (endAt : Nat) : List Nat := by
  classical
  exact (List.range' 0 endAt).filter (fun x => decide (A x))

theorem mem_prefix {A : Nat → Prop} {n x : Nat} :
    x∈prefixList A n ↔ A x ∧ x<n := by
  classical
  simp only [prefixList,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hx,ha⟩
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
    exact ⟨ha,by omega⟩
  · rintro ⟨ha,hx⟩
    exact ⟨List.mem_range'.mpr ⟨x,hx,by omega⟩,ha⟩

private theorem prefix_nd (A : Nat → Prop) (n : Nat) : (prefixList A n).Nodup := by
  classical
  exact List.Nodup.sublist List.filter_sublist (range_nodup 0 n)

private theorem base_formula (p : Nat) : base p=2*p^2 := by
  simp [base,Nat.pow_succ,Nat.mul_assoc]

/-- The complete prefix immediately preceding a prime block has a
quadratic pair bound and a fourth-power counting bound. -/
theorem stage_dip (many : ManyPrimes) (s : Stage) (N : Nat) :
    let p := primeAt many (stage many s N)
    let X := 2*p^2-1
    let k := (prefixList (union many s) (X+1)).length
    k*(k-1)≤2*(p-1) ∧ (k-1)^4 ≤ 2*(X+1) := by
  let p := primeAt many (stage many s N)
  have hp := prime_spec many (stage many s N)
  have positive : 0<base p := by have := base_gt (p:=p) (by dsimp [p]; omega); omega
  have cutoff : 2*p^2-1+1=base p := by rw [← base_formula]; omega
  change (prefixList (union many s) (2*p^2-1+1)).length*((prefixList (union many s) (2*p^2-1+1)).length-1)≤2*(p-1) ∧
      ((prefixList (union many s) (2*p^2-1+1)).length-1)^4≤2*(2*p^2-1+1)
  rw [cutoff]
  let xs := prefixList (union many s) (base p)
  have h := SidonGapCount.bound (ruler many s) xs p (prefix_nd _ _) (by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_prefix.mp hx
    have old := (before_prime_block many s N x hb).mp ha
    have small := (stage many s N).bounded x old
    exact ⟨ha,by dsimp [p]; omega⟩)
  change xs.length*(xs.length-1)≤2*(p-1) ∧ (xs.length-1)^4≤2*base p
  refine ⟨h,?_⟩
  let t:=xs.length-1
  have ht : t*t≤2*p := by
    have h₁ := Nat.mul_le_mul_right t (show t≤xs.length by dsimp [t]; omega)
    change xs.length*t≤2*(p-1) at h
    omega
  have square := Nat.mul_le_mul ht ht
  change t^4≤2*base p
  calc
    t^4=t*t*(t*t) := by simp [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ (2*p)*(2*p) := square
    _ = 2*base p := by simp only [base,Nat.mul_left_comm,Nat.mul_comm]

/-- At the next cutoff the same prime supplies p distinct new marks
below 4p². -/
theorem stage_peak (many : ManyPrimes) (s : Stage) (N : Nat) :
    let p := primeAt many (stage many s N)
    ∃ block : List Nat, block.Nodup ∧ block.length=p ∧
      ∀ x∈block, union many s x ∧ x<4*p^2 := by
  let p := primeAt many (stage many s N)
  change ∃ block : List Nat, block.Nodup ∧ block.length=p ∧ ∀ x∈block, union many s x ∧ x<4*p^2
  have h := prime_spec many (stage many s N)
  have hp : 0<p := by dsimp [p]; omega
  refine ⟨(List.range' 0 p).map (point p),?_,by simp,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (range_nodup 0 p)
    intro a b _ _ ne he
    by_cases hab : a<b
    · have := point_inc hp hab; omega
    · have := point_inc hp (show b<a by omega); omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,he⟩ := List.mem_range'.mp hi
    have hlt : i<p := by omega
    have cap := (point_bounds hlt).2
    have eq : 2*base p=4*p^2 := by rw [base_formula]; omega
    exact ⟨⟨N+1,Or.inr ⟨i,hlt,rfl⟩⟩,by omega⟩

/-- Cofinal cutoffs before and after *the same block* have respectively
a fourth-root upper bound on the entire prefix count and a half-square-root
lower bound on the next prefix count. -/
theorem paired_cutoffs (many : ManyPrimes) (s : Stage) :
    ∀ N : Nat, ∃ p>N, PrimeOrderKernel.PrimeDivisors p ∧
      (let X:=2*p^2-1
       let k:=(prefixList (union many s) (X+1)).length
       k*(k-1)≤2*(p-1) ∧ (k-1)^4≤2*(X+1)) ∧
      ∃ block : List Nat, block.Nodup ∧ block.length=p ∧ ∀ x∈block, union many s x ∧ x<4*p^2 := by
  intro N
  let p:=primeAt many (stage many s N)
  have h := prime_spec many (stage many s N)
  have hg := cap_grows many s N
  exact ⟨p,by dsimp [p]; omega,h.2,stage_dip many s N,stage_peak many s N⟩

end Erdos39.PeakDips
