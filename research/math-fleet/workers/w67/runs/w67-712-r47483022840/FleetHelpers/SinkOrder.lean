import FleetHelpers.ThreeBlockOrientation

noncomputable section
namespace FleetHelpers.SinkOrder
open Finset FleetHelpers.TournamentPattern
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Vertices in reverse topological order. The head has no edge pointing
to any later element of the list. -/
def Reverse (r : I → I → Prop) : List I → Prop
  | [] => True
  | i::l => (∀ j ∈ l, ¬ r i j) ∧ Reverse r l

/-- One discrete left rectangle dominates the corresponding cubic difference. -/
theorem rectangle (w o t T : ℝ) (hw : 0≤w) (ho : o≤t) :
    (max (T-t) 0)^3-(max (T-(t+w)) 0)^3 ≤ 3*w*(o-T)^2 := by
  by_cases ht : T≤t
  · rw [max_eq_right (by linarith only [ht] : T-t≤0),
        max_eq_right (by linarith only [ht,hw] : T-(t+w)≤0)]
    have h := mul_nonneg hw (sq_nonneg (o-T))
    nlinarith only [h]
  have hs : 0≤T-t := by linarith only [lt_of_not_ge ht]
  rw [max_eq_left hs]
  have hle : (T-t)^2 ≤ (o-T)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ho) (by linarith only [ho,hs] : 0≤2*T-t-o)]
  have weighted := mul_le_mul_of_nonneg_left hle hw
  by_cases he : 0 ≤ T-(t+w)
  · rw [max_eq_left he]
    nlinarith only [weighted, mul_nonneg (sq_nonneg w) (by linarith only [hs,he] : 0≤3*(T-t)-w)]
  · rw [max_eq_right (le_of_not_ge he)]
    nlinarith only [weighted, mul_nonneg (sq_nonneg (T-t)) (by linarith only [hw,lt_of_not_ge he] : 0≤3*w-(T-t))]

def weight (x : I → ℝ) (s : Finset I) := ∑ j ∈ s,x j

theorem out_le_complement (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i,0≤x i)
    (total : ∑ i,x i=1) (i : I) (s : Finset I) (absent : ∀ j∈s,¬r i j) :
    outMass r x i ≤ 1-weight x s := by
  classical
  have zero : (∑ j ∈ s,x j*flag (r i j))=0 :=
    sum_eq_zero fun j hj => by simp [flag,absent j hj]
  have split := sum_sdiff (f:=fun j=>x j*flag (r i j)) (subset_univ s)
  have weightSplit := sum_sdiff (f:=x) (subset_univ s)
  have h : (∑ j ∈ univ \ s,x j*flag (r i j)) ≤ ∑ j ∈ univ \ s,x j := by
    apply sum_le_sum
    intro j _
    by_cases h : r i j
    · simp [flag,h]
    · simpa [flag,h] using xn j
  unfold outMass weight
  linarith only [h,split,weightSplit,total,zero]

/-- Any set which has a reverse topological order forces a variance penalty
when its complement carries less mass than the requested threshold. -/
theorem tail (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i,0≤x i) (total : ∑ i,x i=1)
    (irr : ∀ i, ¬r i i) (T : ℝ) (L : List I) (uniq : L.Nodup) (ord : Reverse r L) :
    (max (T-(1-weight x L.toFinset)) 0)^3-(max (T-1) 0)^3 ≤
      3*∑ i ∈ L.toFinset,x i*(outMass r x i-T)^2 := by
  classical
  induction L with
  | nil => simp [weight]
  | cons i l ih =>
    obtain ⟨fresh,hn⟩ := List.nodup_cons.mp uniq
    have off : i∉l.toFinset := by simpa using fresh
    have htail := ih hn ord.2
    have noOut : ∀ j∈(i::l).toFinset,¬r i j := by
      intro j hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with h | h
      · subst j
        exact irr i
      · exact ord.1 j h
    have join : weight x (i::l).toFinset=x i+weight x l.toFinset := by
      simp [weight,off]
    have bound := out_le_complement r x xn total i _ noOut
    rw [join] at bound
    have d := rectangle (x i) (outMass r x i) (1-(x i+weight x l.toFinset)) T (xn i) bound
    rw [show 1-(x i+weight x l.toFinset)+x i=1-weight x l.toFinset by ring] at d
    rw [join,List.toFinset_cons,sum_insert off]
    linarith only [d,htail]

theorem variance (r : I → I → Prop) (x : I → ℝ) (xn : ∀ i,0≤x i) (total : ∑ i,x i=1)
    (irr : ∀ i,¬r i i) (L : List I) (uniq : L.Nodup) (ord : Reverse r L)
    (m : ℝ) (hm : 0≤m) (excluded : 1-weight x L.toFinset=1/3-m) :
    m^3 ≤ 3*∑ i,x i*(outMass r x i-1/3)^2 := by
  have h := tail r x xn total irr (1/3) L uniq ord
  rw [excluded,show (1/3:ℝ)-(1/3-m)=m by ring,max_eq_left hm] at h
  norm_num at h
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun i=>x i*(outMass r x i-1/3)^2)
    (subset_univ L.toFinset) (fun i _ _ => mul_nonneg (xn i) (sq_nonneg _))
  linarith only [h,hh]

#print axioms rectangle
#print axioms out_le_complement
#print axioms tail
#print axioms variance
end FleetHelpers.SinkOrder
