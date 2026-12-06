module

prelude
public import DirectedSmoothOrbit
public import TwoDilationStatistical

@[expose] public section
namespace Erdos41.DirectedCountFrequency
open Finset DriftGrid SmoothDriftGrid DirectedSmoothOrbit CubicDilationObstruction CubicSlowVariation
open TwoDilationFrequency TwoDilationStatistical

def RiseAt (A : Set ℕ) (δ : ℝ) (w : ℕ) :=
  δ≤density A (2*w)-density A w ∨ δ≤density A (3*w)-density A w

def FallAt (A : Set ℕ) (δ : ℝ) (w : ℕ) :=
  δ≤-(density A (2*w)-density A w) ∨ δ≤-(density A (3*w)-density A w)

noncomputable def occurrences (E : ℕ→Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter E

theorem endpoints_arithmetic (P : ℕ) (pp : 0<P) :
    ∃S : ℕ,∃δ : ℝ,0<S ∧ 0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,0<v →
      (v≤P*count A v → ∃s : ℕ,0<s ∧ s≤S ∧ FallAt A δ (s*v)) ∧
      (S*v≤P*count A (S*v) → ∃s : ℕ,0<s ∧ s≤S ∧ RiseAt A δ (s*v)) := by
  obtain ⟨n,δ,δp,all⟩ := endpoints P pp
  let S := 2^n*3^n
  have sp : 0<S := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨S,δ,sp,δp,?_⟩
  intro A B3 v vp
  have cert (q : ℕ×ℕ) (hq : q∈square (n+1)) :
      0<2^q.1*3^q.2 ∧ 2^q.1*3^q.2≤S := by
    obtain ⟨a,b⟩ := mem_product.mp hq
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp a)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp b)))⟩
  have x (q : ℕ×ℕ) : dx (profile A v) q=
      density A (2*((2^q.1*3^q.2)*v))-density A ((2^q.1*3^q.2)*v) := by
    unfold dx profile vertex
    rw [pow_succ]
    congr 2 <;> ring
  have y (q : ℕ×ℕ) : dy (profile A v) q=
      density A (3*((2^q.1*3^q.2)*v))-density A ((2^q.1*3^q.2)*v) := by
    unfold dy profile vertex
    rw [pow_succ]
    congr 2 <;> ring
  constructor
  · intro bottom
    obtain ⟨q,hq,e⟩ := (all A B3 v vp).1 bottom
    rw [x,y] at e
    exact ⟨_,(cert q hq).1,(cert q hq).2,e⟩
  · intro top
    obtain ⟨q,hq,e⟩ := (all A B3 v vp).2 top
    rw [x,y] at e
    exact ⟨_,(cert q hq).1,(cert q hq).2,e⟩

/-- Any one large dense radius yields many upward deviations as well as many
downward deviations, at the same cutoff. All constants depend only on P. -/
theorem both_sign_counts (P : ℕ) (pp : 0<P) :
    ∃S : ℕ,∃δ : ℝ,0<S ∧ 0<δ ∧ ∀A : Set ℕ,NtupleCondition A 3 → ∀v : ℕ,S≤v →
      v≤P*count A v →
      v≤S^2*(occurrences (RiseAt A δ) (4*S*v)).card ∧
      v≤S^2*(occurrences (FallAt A δ) (4*S*v)).card := by
  classical
  obtain ⟨S,δ,sp,δp,all⟩ := endpoints_arithmetic (4*P) (Nat.mul_pos (by decide) pp)
  refine ⟨S,δ,sp,δp,?_⟩
  intro A B3 v large dense
  have vp : 0<v := sp.trans_le large
  have fourP (w : ℕ) (lo : v≤w) (hi : w≤4*v) : w≤(4*P)*count A w := by
    have k := dense.trans (Nat.mul_le_mul_left P (count_mono A lo))
    simpa only [←Nat.mul_assoc] using hi.trans (Nat.mul_le_mul_left 4 k)
  have bigCut : 4*v≤4*S*v := by
    have e := Nat.mul_le_mul_right (4*v) (show 1≤S by omega)
    simp only [Nat.one_mul] at e
    nlinarith only [e]
  let u := v/S+1
  have first : v<S*u := by
    have e := Nat.lt_mul_of_div_lt (show v/S<u by unfold u; omega) sp
    simpa only [Nat.mul_comm] using e
  have last : S*u≤2*v := by
    have e := Nat.div_mul_le_self v S
    change S*(v/S+1)≤2*v
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm S (v/S)]
    omega
  have up : (Icc u (2*u)).card≤S*(occurrences (RiseAt A δ) (4*S*v)).card := by
    apply multiple_count
    intro w hw
    obtain ⟨a,b⟩ := mem_Icc.mp hw
    have wu : 0<u := by unfold u; omega
    have low := Nat.mul_le_mul_left S a
    have high := Nat.mul_le_mul_left S b
    have close : S*w≤4*v := by nlinarith only [high,last]
    obtain ⟨s,s0,ss,h⟩ := (all A B3 w (by omega)).2 (fourP (S*w) (by omega) close)
    refine ⟨s,s0,ss,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos s0 (by omega),?_⟩,h⟩⟩
    exact (Nat.mul_le_mul_right w ss).trans (close.trans bigCut)
  have down : (Icc v (2*v)).card≤S*(occurrences (FallAt A δ) (4*S*v)).card := by
    apply multiple_count
    intro w hw
    obtain ⟨a,b⟩ := mem_Icc.mp hw
    obtain ⟨s,s0,ss,h⟩ := (all A B3 w (by omega)).1 (fourP w a (by omega))
    refine ⟨s,s0,ss,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos s0 (by omega),?_⟩,h⟩⟩
    have e := Nat.mul_le_mul ss b
    nlinarith only [e,Nat.zero_le (S*v)]
  rw [Nat.card_Icc,show 2*u+1-u=u+1 by omega] at up
  rw [Nat.card_Icc,show 2*v+1-v=v+1 by omega] at down
  constructor
  · have p := Nat.mul_le_mul_left S (show u≤S*(occurrences (RiseAt A δ) (4*S*v)).card by omega)
    nlinarith only [p,first.le]
  · have p := Nat.mul_le_mul_right (S*(occurrences (FallAt A δ) (4*S*v)).card) (show 1≤S by omega)
    simp only [Nat.one_mul] at p
    nlinarith only [p,down]

end Erdos41.DirectedCountFrequency
#print axioms Erdos41.DirectedCountFrequency.endpoints_arithmetic
#print axioms Erdos41.DirectedCountFrequency.both_sign_counts
