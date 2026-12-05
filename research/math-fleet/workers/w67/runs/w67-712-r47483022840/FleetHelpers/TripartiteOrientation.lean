import FleetHelpers.SinkOrder
import Mathlib.Tactic.FinCases

noncomputable section
namespace FleetHelpers.TripartiteOrientation
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry mass)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An explicit order of the vertices outside one class, with no outgoing
arc to a vertex later in the list. -/
def OrderedOutside (c : I → Fin 3) (r : I → I → Prop) (b : Fin 3) : Prop :=
  ∃ l : List I,l.Nodup ∧ SinkOrder.Reverse r l ∧ ∀ i,i∈l ↔ c i≠b

theorem complement (c : I → Fin 3) (x : I → ℝ) (hx : ∑ i,x i=1)
    (b : Fin 3) (L : List I) (mem : ∀ i,i∈L ↔ c i≠b) :
    1-SinkOrder.weight x L.toFinset=mass c x b := by
  classical
  have eqs : univ \ L.toFinset = univ.filter (fun i=>c i=b) := by
    ext i
    simp [mem i]
  have h := sum_sdiff (f:=x) (subset_univ L.toFinset)
  rw [eqs,hx] at h
  unfold SinkOrder.weight BlockOrientation.mass
  have diag : (∑ i ∈ univ.filter (fun i=>c i=b),x i) = ∑ i,x i*flag (c i=b) := by
    simp [sum_filter,flag,mul_ite]
  linarith only [h,diag]

theorem scalar {s t u V D : ℝ} (hs : s≤0) (sum : s+t+u=0)
    (gap : 5/9-D=3*V+3*s*t*u) (tail : (-s)^3≤3*V) :
    (-s)^3/4≤5/9-D := by
  have z : s=-(t+u) := by linarith only [sum]
  have ha := mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg (t-u))
  rw [z] at gap tail ha ⊢
  nlinarith only [gap,tail,ha]

/-- A single class lighter than one third forces a cubic loss whenever
the orientation on its complement is acyclic. -/
theorem stability (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1)
    (b : Fin 3) (ordered : OrderedOutside c r b) (small : mass c x b≤1/3) :
    (1/3-mass c x b)^3/4 ≤ 5/9-score (entry c r) x := by
  obtain ⟨L,uniq,ord,mem⟩ := ordered
  have take := SinkOrder.variance r x xn hx (fun i h => asym h h) L uniq ord
    (1/3-mass c x b) (sub_nonneg.mpr small) (by rw [complement c x hx b L mem]; ring)
  let s : Fin 3 → ℝ := fun j=>mass c x j-1/3
  have ht := BlockOrientation.mass_sum c x hx
  rw [Fin.sum_univ_three] at ht
  have hs : s 0+s 1+s 2=0 := by dsimp [s]; linarith only [ht]
  have h : s b≤0 := sub_nonpos.mpr small
  have t : (-(s b))^3 ≤ 3*∑ i,x i*(outMass r x i-1/3)^2 := by
    dsimp [s]
    simpa only [neg_sub] using take
  have id := ThreeBlockOrientation.exact_gap c r asym inside across x hx
  change 5/9-score (entry c r) x = _ + 3*s 0*s 1*s 2 at id
  rw [show 1/3-mass c x b=-(s b) by dsimp [s]; ring]
  fin_cases b
  · exact scalar h hs id t
  · exact scalar (s:=s 1) (t:=s 0) (u:=s 2) h (by linarith only [hs]) (by rw [id]; ring) t
  · exact scalar (s:=s 2) (t:=s 0) (u:=s 1) h (by linarith only [hs]) (by rw [id]; ring) t

theorem upper (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (orders : ∀ b,OrderedOutside c r b)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) : score (entry c r) x≤5/9 := by
  have ht := BlockOrientation.mass_sum c x hx
  rw [Fin.sum_univ_three] at ht
  have small : ∃ b,mass c x b≤1/3 := by
    by_cases h₀ : mass c x 0≤1/3
    · exact ⟨0,h₀⟩
    by_cases h₁ : mass c x 1≤1/3
    · exact ⟨1,h₁⟩
    exact ⟨2,by linarith only [ht,lt_of_not_ge h₀,lt_of_not_ge h₁]⟩
  obtain ⟨b,hb⟩ := small
  have bound := stability c r asym inside across x xn hx b (orders b) hb
  linarith only [bound,pow_nonneg (sub_nonneg.mpr hb) 3]

theorem equality (c : I → Fin 3) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (orders : ∀ b,OrderedOutside c r b)
    (x : I → ℝ) (xn : ∀ i,0≤x i) (hx : ∑ i,x i=1) (sat : score (entry c r) x=5/9) :
    (∀ b,mass c x b=1/3) ∧ (∀ i,0<x i → outMass r x i=1/3) := by
  have ge (b : Fin 3) : 1/3≤mass c x b := by
    by_contra! h
    have bound := stability c r asym inside across x xn hx b (orders b) h.le
    rw [sat] at bound
    linarith only [bound,pow_pos (sub_pos.mpr h) 3]
  have ht := BlockOrientation.mass_sum c x hx
  rw [Fin.sum_univ_three] at ht
  have eq (b : Fin 3) : mass c x b=1/3 := by
    fin_cases b
    · change mass c x 0=1/3
      linarith only [ht,ge 0,ge 1,ge 2]
    · change mass c x 1=1/3
      linarith only [ht,ge 0,ge 1,ge 2]
    · change mass c x 2=1/3
      linarith only [ht,ge 0,ge 1,ge 2]
  exact ⟨eq,(BlockOrientation.equality c r asym inside across x xn hx (fun b=>(eq b).le) sat).1⟩

#print axioms stability
#print axioms upper
#print axioms equality
end FleetHelpers.TripartiteOrientation
