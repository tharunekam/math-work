import FleetHelpers.UniformForks
import Mathlib.Tactic
import Mathlib.Data.Real.Basic

namespace FleetHelpers.OrdinaryArcRepair
open Finset FleetHelpers.UniformForks
variable {V : Type*} [Fintype V] [DecidableEq V]

def direction (A : Finset (V×V)) (i j : V) : Bool := decide ((i,j)∈A)
def Oriented (A : Finset (V×V)) := ∀ i j : V,(i,j)∈A → (j,i)∉A
def Valid (H : Finset (Finset V)) (A : Finset (V×V)) :=
  ∀ p∈forks (direction A),vertices p∉H

private theorem fork_sub {A B : Finset (V×V)} (sub : B⊆A) :
    forks (direction B) ⊆ forks (direction A) := by
  intro p hp
  obtain ⟨inside,size⟩ := mem_powersetCard.mp (mem_sigma.mp hp).2
  apply mem_sigma.mpr
  refine ⟨mem_univ _,mem_powersetCard.mpr ⟨?_,size⟩⟩
  intro j hj
  have h := (mem_filter.mp (inside hj)).2
  apply mem_filter.mpr
  exact ⟨mem_univ _,decide_eq_true (sub (of_decide_eq_true h))⟩

private theorem oriented_sub {A B : Finset (V×V)} (sub : B⊆A) (a : Oriented A) :
    Oriented B := fun i j h k=>a i j (sub h) (sub k)

private theorem erase_centre_arc (H : Finset (Finset V)) (A : Finset (V×V))
    (orient : Oriented A) (valid : Valid H A) (p : Σ _ : V, Finset V)
    (hp : p∈forks (direction A)) {j : V} (leaf : j∈p.2) :
    Valid (insert (vertices p) H) (A.erase (p.1,j)) := by
  intro q hq added
  have hqA := fork_sub (erase_subset _ A) hq
  rcases mem_insert.mp added with eq|old
  · have asym : ∀ x y,direction A x y=true → direction A y x≠true := by
      intro x y f b
      exact orient x y (of_decide_eq_true f) (of_decide_eq_true b)
    have same : q=p := unique (direction A) asym hqA hp eq
    subst q
    have h := (mem_filter.mp ((mem_powersetCard.mp (mem_sigma.mp hq).2).1 leaf)).2
    exact notMem_erase (p.1,j) A (of_decide_eq_true h)
  · exact valid q hqA old

/-- Adding any one ordinary triple requires deleting at most one arc.
A fork on its support has a unique centre, so deleting one of its two
outgoing arcs repairs every possible violation at once. -/
theorem one (H : Finset (Finset V)) (A : Finset (V×V)) (orient : Oriented A)
    (valid : Valid H A) (s : Finset V) :
    ∃ B⊆A,Oriented B ∧ Valid (insert s H) B ∧ A.card≤B.card+1 := by
  classical
  by_cases found : ∃ p∈forks (direction A),vertices p=s
  · obtain ⟨p,hp,rfl⟩ := found
    have size := (mem_powersetCard.mp (mem_sigma.mp hp).2).2
    obtain ⟨j,leaf⟩ := card_pos.mp (by omega : 0<p.2.card)
    have arc : (p.1,j)∈A := of_decide_eq_true
      ((mem_filter.mp ((mem_powersetCard.mp (mem_sigma.mp hp).2).1 leaf)).2)
    refine ⟨A.erase (p.1,j),erase_subset _ A,oriented_sub (erase_subset _ A) orient,
      erase_centre_arc H A orient valid p hp leaf,?_⟩
    rw [card_erase_of_mem arc]
    have pos : 0<A.card := card_pos.mpr ⟨_,arc⟩
    omega
  · refine ⟨A,Subset.rfl,orient,?_,by omega⟩
    intro p hp hs
    rcases mem_insert.mp hs with eq|old
    · exact found ⟨p,hp,eq⟩
    · exact valid p hp old

/-- A template can be repaired for any prescribed ordinary supergraph
by losing at most one arc per added ordinary edge. -/
theorem add_family (X H : Finset (Finset V)) (A : Finset (V×V))
    (orient : Oriented A) (valid : Valid H A) :
    ∃ B⊆A, Oriented B ∧ Valid (H∪X) B ∧ A.card ≤ B.card+X.card := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,orient,by simpa using valid,by simp⟩
  | @insert s T hs ih =>
    obtain ⟨C,ca,oc,vc,sz⟩ := ih
    obtain ⟨B,bc,ob,vb,sb⟩ := one (H∪T) C oc vc s
    have join : H∪insert s T=insert s (H∪T) := by ext i; simp only [mem_union,mem_insert]; tauto
    refine ⟨B,bc.trans ca,ob,join.symm ▸ vb,?_⟩
    rw [card_insert_of_notMem hs]
    omega

theorem monotone_score (H K : Finset (Finset V)) (hk : H⊆K)
    (A : Finset (V×V)) (orient : Oriented A) (valid : Valid H A) :
    ∃ B⊆A, Oriented B ∧ Valid K B ∧
      (2*H.card+A.card)+(K.card-H.card)≤2*K.card+B.card := by
  classical
  obtain ⟨B,ba,ob,vb,sz⟩ := add_family (K\H) H A orient valid
  have same : H∪(K\H)=K := by
    ext i
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hk h
      · exact h.1
    · intro h
      by_cases q : i∈H
      · exact Or.inl q
      · exact Or.inr ⟨h,q⟩
  rw [same] at vb
  have hc := card_le_card hk
  have diff := card_sdiff_of_subset hk
  refine ⟨B,ba,ob,vb,?_⟩
  omega

/-- If the costs of the two outgoing arcs are compared, removing the one
with the smaller target mass maximizes the gain from the added triple. -/
theorem weighted_step (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (ratio : x≤2*max y z) : 3*x^2*min y z ≤ 6*x*y*z := by
  rcases le_total y z with h|h
  · rw [max_eq_right h] at ratio
    rw [min_eq_left h]
    nlinarith only [mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr ratio)]
  · rw [max_eq_left h] at ratio
    rw [min_eq_right h]
    nlinarith only [mul_nonneg (mul_nonneg hx hz) (sub_nonneg.mpr ratio)]

noncomputable def arcWeight (x : V→ℝ) (A : Finset (V×V)) :=
  ∑ p∈A,3*(x p.1)^2*x p.2

noncomputable def ordinaryWeight (x : V→ℝ) (H : Finset (Finset V)) :=
  ∑ s∈H,6*(∏ i∈s,x i)

/-- With masses differing by at most a factor of two, every insertable
ordinary triple can be accommodated without decreasing the whole score. -/
theorem weighted (H : Finset (Finset V)) (A : Finset (V×V)) (orient : Oriented A)
    (valid : Valid H A) (s : Finset V) (missing : s∉H)
    (x : V→ℝ) (xn : ∀ i,0≤x i) (ratio : ∀ i j,x i≤2*x j) :
    ∃ B⊆A,Oriented B ∧ Valid (insert s H) B ∧
      ordinaryWeight x H+arcWeight x A≤ordinaryWeight x (insert s H)+arcWeight x B := by
  classical
  have increase : ordinaryWeight x (insert s H)=6*(∏ i∈s,x i)+ordinaryWeight x H :=
    sum_insert missing
  by_cases found : ∃ p∈forks (direction A),vertices p=s
  · obtain ⟨⟨i,t⟩,hp,heq⟩ := found
    obtain ⟨out,sz⟩ := mem_powersetCard.mp (mem_sigma.mp hp).2
    obtain ⟨a,b,ne,ht⟩ := card_eq_two.mp sz
    subst t
    have ia : (i,a)∈A := of_decide_eq_true ((mem_filter.mp (out (by simp))).2)
    have ib : (i,b)∈A := of_decide_eq_true ((mem_filter.mp (out (by simp))).2)
    have ni : i≠a := by
      intro eq
      have loop : (i,i)∈A := by simpa only [←eq] using ia
      exact orient i i loop loop
    have nj : i≠b := by
      intro eq
      have loop : (i,i)∈A := by simpa only [←eq] using ib
      exact orient i i loop loop
    let j := if x a ≤ x b then a else b
    have leaf : j∈({a,b} : Finset V) := by
      dsimp [j]
      split <;> simp
    have wt : x j=min (x a) (x b) := by
      by_cases h : x a≤x b
      · simp [j,h,min_eq_left h]
      · simp [j,h,min_eq_right (le_of_not_ge h)]
    have arc : (i,j)∈A := of_decide_eq_true ((mem_filter.mp (out leaf)).2)
    have product : (∏ k∈s,x k)=x i*x a*x b := by
      rw [←heq]
      simp [vertices,ni,nj,ne,mul_assoc]
    have enough := weighted_step (x i) (x a) (x b) (xn i) (xn a) (xn b)
      ((ratio i a).trans (mul_le_mul_of_nonneg_left (le_max_left (x a) (x b)) (by norm_num)))
    have removed : arcWeight x (A.erase (i,j))+3*(x i)^2*x j=arcWeight x A :=
      sum_erase_add A (fun p=>3*(x p.1)^2*x p.2) arc
    have still := erase_centre_arc H A orient valid ⟨i,{a,b}⟩ hp leaf
    rw [heq] at still
    refine ⟨A.erase (i,j),erase_subset _ A,oriented_sub (erase_subset _ A) orient,still,?_⟩
    rw [increase,product]
    rw [wt] at removed
    linarith only [enough,removed]
  · refine ⟨A,Subset.rfl,orient,?_,?_⟩
    · intro p hp h
      rcases mem_insert.mp h with eq|old
      · exact found ⟨p,hp,eq⟩
      · exact valid p hp old
    · rw [increase]
      have pos := Finset.prod_nonneg (s:=s) (fun i _=>xn i)
      linarith only [pos]

end FleetHelpers.OrdinaryArcRepair
