module

prelude
public import DirectedCountFrequency
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Erdos41.SamePrimeDrift
open Finset DriftGrid MixedDriftGrid SmoothDriftGrid DirectedSmoothOrbit CubicDilationObstruction
open CubicSlowVariation TwoDilationFrequency TwoDilationStatistical DirectedCountFrequency

def Site (A : Set ℕ) (d : ℕ) (s : Bool) (δ : ℝ) (w : ℕ) :=
  δ≤oriented s (density A (d*w)-density A w)

def EitherSite (A : Set ℕ) (sx sy : Bool) (δ : ℝ) (w : ℕ) :=
  Site A 2 sx δ w ∨ Site A 3 sy δ w

private theorem profile_dx (A : Set ℕ) (w : ℕ) (q : ℕ×ℕ) :
    dx (profile A w) q=density A (2*vertex w q.1 q.2)-density A (vertex w q.1 q.2) := by
  unfold dx profile
  rw [SmoothDriftGrid.xmove]

private theorem profile_dy (A : Set ℕ) (w : ℕ) (q : ℕ×ℕ) :
    dy (profile A w) q=density A (3*vertex w q.1 q.2)-density A (vertex w q.1 q.2) := by
  unfold dy profile
  rw [SmoothDriftGrid.ymove]

theorem mixed_counts (P : ℕ) (pp : 0<P) :
    ∃H : ℕ,∃δ : ℝ,0<H ∧ 0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,H≤v →
      v≤P*count A v → ∀sx sy : Bool,
      v≤H^2*(occurrences (EitherSite A sx sy δ) (4*H*v)).card := by
  classical
  obtain ⟨n,δ,δp,all⟩ := mixed_endpoints (4*P) (Nat.mul_pos (by decide) pp)
  let H := 2^n*3^n
  have hp : 0<H := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have pow_bound (i j : ℕ) (ile : i≤n) (jle : j≤n) : 2^i*3^j≤H := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ile) (Nat.pow_le_pow_right (by decide) jle)
  refine ⟨H,δ,hp,δp,?_⟩
  intro A B3 v large dense sx sy
  let Z := 2^(corner sx n)*3^(corner sy n)
  have zp : 0<Z := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have zh : Z≤H := pow_bound _ _ (by cases sx <;> simp [corner]) (by cases sy <;> simp [corner])
  let u := v/Z+1
  have up : 0<u := by unfold u; omega
  have first : v<Z*u := by
    simpa only [Nat.mul_comm] using Nat.lt_mul_of_div_lt (show v/Z<u by unfold u; omega) zp
  have last : Z*u≤2*v := by
    have e := Nat.div_mul_le_self v Z
    change Z*(v/Z+1)≤2*v
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm Z (v/Z)]
    omega
  have two : u≤2*v := by
    have e := Nat.mul_le_mul_right u (show 1≤Z by omega)
    simp only [Nat.one_mul] at e
    omega
  let E := EitherSite A sx sy δ
  have counted : (Icc u (2*u)).card≤H*(occurrences E (4*H*v)).card := by
    apply multiple_count
    intro w hw
    obtain ⟨lo,hi⟩ := mem_Icc.mp hw
    have firstW := Nat.mul_le_mul_left Z lo
    have lastW := Nat.mul_le_mul_left Z hi
    have near : Z*w≤4*v := by nlinarith only [lastW,last]
    have wk := Nat.mul_le_mul_left P (count_mono A (show v≤Z*w by omega))
    have load : Z*w≤(4*P)*count A (Z*w) := by
      have h := Nat.mul_le_mul_left 4 (dense.trans wk)
      nlinarith only [near,h]
    obtain ⟨q,hq,step⟩ := all A B3 w (by omega) sx sy load
    obtain ⟨qi,qj⟩ := mem_product.mp hq
    let s := 2^q.1*3^q.2
    have sp : 0<s := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have sh : s≤H := pow_bound _ _ (Nat.le_of_lt_succ (mem_range.mp qi)) (Nat.le_of_lt_succ (mem_range.mp qj))
    have lim : s*w≤4*H*v := by
      have b := Nat.mul_le_mul sh (show w≤4*v by omega)
      nlinarith only [b]
    rw [profile_dx,profile_dy] at step
    exact ⟨s,sp,sh,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos sp (by omega),lim⟩,step⟩⟩
  rw [Nat.card_Icc,show 2*u+1-u=u+1 by omega] at counted
  have p := Nat.mul_le_mul_left H (show u≤H*(occurrences E (4*H*v)).card by omega)
  have k := Nat.mul_le_mul_right u zh
  nlinarith only [first.le,k,p]

private theorem sum_of_union (A : Set ℕ) (sx sy : Bool) (δ : ℝ) (N : ℕ) :
    (occurrences (EitherSite A sx sy δ) N).card≤
      (occurrences (Site A 2 sx δ) N).card+(occurrences (Site A 3 sy δ) N).card := by
  classical
  have sub : occurrences (EitherSite A sx sy δ) N⊆
      occurrences (Site A 2 sx δ) N∪occurrences (Site A 3 sy δ) N := by
    intro w hw
    obtain ⟨radius,h⟩ := mem_filter.mp hw
    rcases h with left|right
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨radius,left⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨radius,right⟩))
  exact (card_le_card sub).trans (card_union_le _ _)

private theorem four_cases (v k a b c d : ℕ)
    (ac : v≤k*(a+c)) (ad : v≤k*(a+d)) (bc : v≤k*(b+c)) (bd : v≤k*(b+d)) :
    (v≤2*k*a ∧ v≤2*k*b) ∨ (v≤2*k*c ∧ v≤2*k*d) := by
  simp only [Nat.mul_add] at *
  simp only [Nat.mul_assoc]
  omega

/-- At every sufficiently large individually dense base, a SINGLE multiplier,
either 2 or 3, produces many rises and separately many falls at one cutoff. -/
theorem same_prime (P : ℕ) (pp : 0<P) :
    ∃H : ℕ,∃δ : ℝ,0<H ∧ 0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,H≤v →
      v≤P*count A v → ∃q : ℕ,(q=2 ∨ q=3) ∧
      v≤2*H^2*(occurrences (Site A q true δ) (4*H*v)).card ∧
      v≤2*H^2*(occurrences (Site A q false δ) (4*H*v)).card := by
  obtain ⟨H,δ,hp,δp,all⟩ := mixed_counts P pp
  refine ⟨H,δ,hp,δp,?_⟩
  intro A B3 v hv dense
  let N := 4*H*v
  let C (q : ℕ) (s : Bool) := (occurrences (Site A q s δ) N).card
  have e (x y : Bool) : v≤H^2*(C 2 x+C 3 y) :=
    (all A B3 v hv dense x y).trans (Nat.mul_le_mul_left _ (sum_of_union A x y δ N))
  rcases four_cases v (H^2) _ _ _ _ (e true true) (e true false) (e false true) (e false false) with two|three
  · exact ⟨2,Or.inl rfl,two⟩
  · exact ⟨3,Or.inr rfl,three⟩

end Erdos41.SamePrimeDrift
#print axioms Erdos41.SamePrimeDrift.mixed_counts
#print axioms Erdos41.SamePrimeDrift.same_prime
