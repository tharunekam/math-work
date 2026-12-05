module
prelude
public import WideEmptyStarts

@[expose] public section
namespace Erdos41.WideHarmonicTiling
open WideDyadicHarmonic WideCubicScaleMass WideEmptyStarts
open WideScaleIntegral CrossingScaleGeometry

def ratio (h : Nat) := 16*4^(levels h)
def scale (h M n : Nat) := M*(ratio h)^n

theorem upper_mul (h M s : Nat) : upper h (M*s)=s*upper h M := by
  dsimp only [upper,U,base]; ac_rfl

theorem lower_mul (h M s : Nat) : lower h (M*s)=s*lower h M := by
  dsimp only [lower,base]; ac_rfl

theorem scale_succ (h M n : Nat) : scale h M (n+1)=scale h M n*ratio h := by
  dsimp only [scale]; rw [Nat.pow_succ,Nat.mul_assoc]

theorem ratio_pos (h : Nat) : 0<ratio h := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

theorem separated {h M : Nat} (hp : 0<h) (mp : 0<M) : upper h M<lower h (M*ratio h) := by
  let Z := h*(base (levels h) M*4^(levels h))
  have zp : 0<Z := Nat.mul_pos hp (Nat.mul_pos (base_pos mp) (Nat.pow_pos (by decide)))
  have a : upper h M=35*Z := by dsimp [upper,U,Z]; ac_rfl
  have b : lower h (M*ratio h)=64*Z := by dsimp [lower,base,ratio,Z]; grind only
  rw [a,b]; omega

theorem measure_append (xs ys : List Nat) (w : Nat → Nat) :
    measure (xs++ys) w=measure xs w+measure ys w := by
  simp only [WideDyadicHarmonic.measure,List.map_append,List.sum_append_nat]

theorem measure_scale (xs : List Nat) (P c : Nat) :
    c*measure xs (fun k => P/k)≤measure xs (fun k => (c*P)/k) := by
  induction xs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons k xs ih =>
    change c*(P/k+measure xs (fun k => P/k))≤(c*P)/k+measure xs (fun k => (c*P)/k)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_div_le_mul_div_assoc c P k) ih

/-- At every starting scale and after any number of complete geometric
blocks, actual distinct h-empty starts contribute linearly many units of
normalized reciprocal mass, with an absolute width-independent slope. -/
theorem moving_blocks (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat}
    (hp : 0<h) (mp : 0<M) (n : Nat) :
    let B := scale h M n
    ∃xs : List Nat, xs.Nodup ∧
      (∀k∈xs,lower h M≤k ∧ k<lower h B ∧ empty A h k) ∧
      (n*levels h)*upper h B≤34440*measure xs (fun k => upper h B/k) := by
  induction n with
  | zero =>
    refine ⟨[],List.nodup_nil,by simp,?_⟩
    simp [WideDyadicHarmonic.measure]
  | succ n ih =>
    let B := scale h M n
    let Q := ratio h
    let T := upper h B
    have pos : 0<B := Nat.mul_pos mp (Nat.pow_pos (ratio_pos h))
    obtain ⟨xs,nd,mx,old⟩ := ih
    let ys := starts A h B
    have my : ∀k∈ys,lower h B≤k ∧ k≤T ∧ empty A h k := fun _ hy => starts_mem.mp hy
    have step : scale h M (n+1)=B*Q := scale_succ h M n
    have room := separated hp pos
    change T<lower h (B*Q) at room
    have lowerorder : lower h M≤lower h B := by
      change lower h M≤lower h (M*Q^n)
      rw [lower_mul]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (ratio_pos h))
    have nextorder : lower h B≤lower h (B*Q) := by
      rw [lower_mul]
      exact Nat.le_mul_of_pos_left _ (ratio_pos h)
    refine ⟨xs++ys,List.nodup_append.mpr ⟨nd,CubicDeletionBox.pick_nodup _ List.nodup_range,?_⟩,?_,?_⟩
    · intro a ha b hb
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (mx a ha).2.1 (my b hb).1)
    · intro k hk
      rw [step]
      rcases List.mem_append.mp hk with h1|h2
      · obtain ⟨lo,hi,clear⟩ := mx k h1
        exact ⟨lo,Nat.lt_of_lt_of_le hi nextorder,clear⟩
      · obtain ⟨lo,hi,clear⟩ := my k h2
        exact ⟨Nat.le_trans lowerorder lo,Nat.lt_of_le_of_lt hi room,clear⟩
    · have current := block_mass A valid hp pos
      change levels h*T≤34440*measure ys (fun k => T/k) at current
      change (n*levels h)*T≤34440*measure xs (fun k => T/k) at old
      have combine : ((n+1)*levels h)*T≤34440*measure (xs++ys) (fun k => T/k) := by
        rw [Nat.succ_mul,Nat.add_mul,measure_append,Nat.mul_add]
        exact Nat.add_le_add old current
      have lifted := Nat.mul_le_mul_left Q combine
      have a : Q*(((n+1)*levels h)*T)=((n+1)*levels h)*(Q*T) := by ac_rfl
      have b : Q*(34440*measure (xs++ys) (fun k => T/k))=
          34440*(Q*measure (xs++ys) (fun k => T/k)) := by ac_rfl
      rw [a,b] at lifted
      rw [step,upper_mul]
      exact Nat.le_trans lifted (Nat.mul_le_mul_left 34440 (measure_scale (xs++ys) T Q))

end Erdos41.WideHarmonicTiling
#print axioms Erdos41.WideHarmonicTiling.moving_blocks
