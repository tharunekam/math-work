module
prelude
public import MovingRankGap
public import MovingRankSurge
public import CubicGapMoment

@[expose] public section
namespace Erdos41.UniformMovingRankTail
open CrossingHorizon CubicGapCharge CubicGapPartition WideDyadicHarmonic WideCubicScaleMass
open WideEmptyStarts WideHarmonicTiling SmoothStretchCrossing MovingRankTransfer

/-- The number of cube scales is polynomial in the requested gap width. -/
theorem level_polynomial (h : Nat) : levels h=127008*h^3+4 := by
  dsimp only [levels,budget,WideCubicModel.G]; grind only

theorem width_le_levels (h : Nat) (hp : 0<h) : h≤levels h := by
  have cube : h≤h^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hp (by decide : 1≤3)
  rw [level_polynomial]; omega

/-- The cost of the initial rank height takes only linearly many binary
exponents in the number of cube scales. -/
private theorem binary_core (h L : Nat) (hpow : h≤2^L) : 4608*(4*h*16^L+1)≤2^(5*L+16) := by
  have cap := Nat.mul_le_mul_right (16^L) (Nat.mul_le_mul_left 4 hpow)
  have prod : 4*2^L*16^L=2^(5*L+2) := by
    have eq : 16^L=2^(4*L) := by rw [Nat.pow_mul]
    rw [eq]
    change 2^2*2^L*2^(4*L)=2^(5*L+2)
    rw [←Nat.pow_add 2 2 L,←Nat.pow_add 2 (2+L) (4*L),show 2+L+4*L=5*L+2 by omega]
  rw [prod] at cap
  have pos : 0<2^(5*L+2) := Nat.pow_pos (by decide)
  have grow : 4*h*16^L+1≤2*2^(5*L+2) := by omega
  have final := Nat.mul_le_mul (by decide : 4608≤8192) grow
  have combine : 8192*(2*2^(5*L+2))=2^(5*L+16) := by
    rw [←Nat.mul_assoc]
    change 2^14*2^(5*L+2)=2^(5*L+16)
    rw [←Nat.pow_add,show 14+(5*L+2)=5*L+16 by omega]
  rw [combine] at final
  exact final

theorem binary_price (h : Nat) (hp : 0<h) : 4608*(lower h 1+1)≤2^(5*levels h+16) := by
  have pow := Nat.le_trans (width_le_levels h hp) (Nat.le_of_lt (Nat.lt_pow_self (n:=levels h) (a:=2) (by decide)))
  simpa only [WideEmptyStarts.lower,CrossingScaleGeometry.base,Nat.mul_one] using binary_core h (levels h) pow

def threshold (K : Nat) := 16*(6*levels (54*(4*K)+1)+16)

theorem threshold_polynomial (K : Nat) :
    threshold K=12192768*(216*K+1)^3+640 := by
  rw [threshold,level_polynomial]
  grind only

/-- Simultaneously for all rows and moving rank intervals. Width of
order K³ suffices to force the absolute tail lower bound at threshold K. -/
theorem at_width (K : Nat) (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (q : Nat) (late : threshold K≤q)
    (m N : Nat) (mp : 0<m) (endpoint : m*2^q≤N) :
    ∃T,0<T ∧ q*T≤6612480*measure (selected m N K f) (weight f T) := by
  let h := 54*(4*K)+1
  let A := lower h 1
  let d := 2*levels h+4
  let C := 4608*(A+1)
  let t := q/16
  let R := 512*(t+1)
  let n := m*2^(8*t)
  let g := segment f m
  have history : 6*levels h+16≤t := by change 16*(6*levels h+16)≤q at late; dsimp only [t]; omega
  have small := width_le_levels h (Nat.succ_pos _)
  have kbound : K≤h := by dsimp only [h]; omega
  have price0 : C≤2^t := Nat.le_trans (binary_price h (Nat.succ_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have mins : C≤2^t ∧ d≤t ∧ K≤t ∧ 0<t ∧ q≤32*t ∧ 8*t+1≤q := by
    refine ⟨price0,?_⟩; dsimp only [d,t] at *; omega
  have rp : 0<R := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have fit := Nat.pow_le_pow_right (by decide : 0<2) mins.2.2.2.2.2
  have envelope := Nat.le_trans (Nat.mul_le_mul_left m fit) endpoint
  rw [Nat.pow_succ,←Nat.mul_assoc] at envelope
  change n*2≤N at envelope
  have mn : m≤n := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))
  by_cases low : g m<(R*m)^3
  · have a : lower h R=R*A := by
      have eq := lower_mul h 1 R
      simpa only [Nat.one_mul] using eq
    have price : 9*(lower h R+1)≤2^(2*t) := by
      rw [a]
      have le : R*A+1≤R*(A+1) := by rw [Nat.mul_succ]; omega
      have bound := Nat.mul_le_mul_left 9 le
      have eq : 9*(R*(A+1))=C*(t+1) := by dsimp only [R,C]; grind only
      rw [eq] at bound
      have lin := Nat.lt_pow_self (n:=t) (a:=2) (by decide)
      have paid := Nat.mul_le_mul mins.1 lin
      rw [←Nat.pow_add,show t+t=2*t by omega] at paid
      exact Nat.le_trans bound paid
    have after : 2*(2*t+d)≤8*t := by omega
    obtain ⟨T,tp,result⟩ := MovingRankGap.window g (segment_increasing f inc m) (segment_unique f inc valid m)
      (4*K) m n R (2*t) (8*t) rp mp low price after (Nat.le_refl _)
    let ga := measure (selected m n (4*K) g) (weight g T)
    let fa := measure (selected m N K f) (weight f (8*T))
    change (8*t)*T≤206640*ga at result
    have move : ga≤fa := shift f inc m n N K T (by omega)
    have paid := Nat.le_trans result (Nat.mul_le_mul_left 206640 move)
    have ratio : 8*q≤32*(8*t) := by omega
    have first := Nat.mul_le_mul_right T ratio
    have last := Nat.mul_le_mul_left 32 paid
    have lhs : q*(8*T)=(8*q)*T := by ac_rfl
    have rhs : 32*((8*t)*T)=(32*(8*t))*T := by ac_rfl
    rw [rhs,←Nat.mul_assoc 32 206640] at last
    exact ⟨8*T,Nat.mul_pos (by decide) tp,by rw [lhs]; exact Nat.le_trans first last⟩
  · have rlin : 4*K+8*q≤R := by dsimp only [R]; omega
    have rpow : R≤R^3 := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right rp (by decide : 1≤3)
    have steps := Nat.mul_le_mul_right (m^3) (Nat.le_trans rlin rpow)
    rw [←Nat.mul_pow] at steps
    have big : (4*K+8*q)*m^3≤f (m+m)-f m := by
      change ¬f (m+m)-f m<(R*m)^3 at low
      omega
    obtain ⟨T,tp,value⟩ := MovingRankSurge.surge f inc K q m N mp (by omega) big
    exact ⟨T,tp,Nat.le_trans value (Nat.le_mul_of_pos_left _ (by decide : 0<6612480))⟩

theorem uniform (K : Nat) :
    ∃q₀,∀(f : Nat → Nat), Increasing f → ListTripleBridge.Unique (fun x => ∃i,f i=x) →
      ∀q,q₀≤q → ∀m N,0<m → m*2^q≤N →
      ∃T,0<T ∧ q*T≤6612480*measure (selected m N K f) (weight f T) :=
  ⟨threshold K,at_width K⟩

/-- The logarithmic normalized-gap square mean diverges uniformly on
moving intervals, with every fixed cutoff K. -/
theorem quadratic_at_width (K : Nat) (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (q : Nat) (late : threshold K≤q)
    (m N : Nat) (mp : 0<m) (edge : m*2^q≤N) : ∃T,0<T ∧ K*q*T≤6612480*
      measure (selected m N K f) (CubicGapMoment.squareWeight f T) := by
  obtain ⟨T,tp,part⟩ := at_width K f inc valid q late m N mp edge
  let xs := selected m N K f
  have dom := CubicGapMoment.measure_mul_le xs (weight f T) (CubicGapMoment.squareWeight f T) K
    (fun j hj => CubicGapMoment.square_domination f T j K (Nat.le_of_lt (selected_mem.mp hj).2.2))
  have grow := Nat.mul_le_mul_left K part
  have force : K*(6612480*measure xs (weight f T))=6612480*(K*measure xs (weight f T)) := by ac_rfl
  rw [←Nat.mul_assoc K q T,force] at grow
  exact ⟨T,tp,Nat.le_trans grow (Nat.mul_le_mul_left 6612480 dom)⟩

theorem quadratic (K : Nat) :
    ∃q₀,∀(f : Nat → Nat), Increasing f → ListTripleBridge.Unique (fun x => ∃i,f i=x) →
      ∀q,q₀≤q → ∀m N,0<m → m*2^q≤N → ∃T,0<T ∧ K*q*T≤6612480*
      measure (selected m N K f) (CubicGapMoment.squareWeight f T) :=
  ⟨threshold K,quadratic_at_width K⟩

end Erdos41.UniformMovingRankTail
#print axioms Erdos41.UniformMovingRankTail.binary_price
#print axioms Erdos41.UniformMovingRankTail.threshold_polynomial
#print axioms Erdos41.UniformMovingRankTail.at_width
#print axioms Erdos41.UniformMovingRankTail.quadratic_at_width
#print axioms Erdos41.UniformMovingRankTail.uniform
#print axioms Erdos41.UniformMovingRankTail.quadratic
