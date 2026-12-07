import Mathlib

namespace Erdos132.FiniteVisibility
open Finset
open scoped Classical

/-- A fixed set of coordinates has prescribed labels. A disjoint set excludes
a fixed palette. All other coordinates are free. -/
noncomputable def assignments {C L : Type*} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] (F G : Finset C) (bad : Finset L) (f : C→L) :
    Finset (C→L) :=
  Fintype.piFinset (fun i=>if i∈F then {f i} else if i∈G then univ \ bad else univ)

theorem assignments_card {C L : Type*} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] (F G : Finset C) (bad : Finset L) (f : C→L)
    (disj : Disjoint F G) :
    (assignments F G bad f).card =
      (Fintype.card L)^(Fintype.card C-(F.card+G.card))*
      (Fintype.card L-bad.card)^G.card := by
  classical
  let U := (univ : Finset C) \ (F∪G)
  let w (i : C) := (if i∈F then {f i} else if i∈G then univ \ bad else univ : Finset L).card
  have a : (∏i∈F,w i)=1 := by
    calc
      _=∏_i∈F,(1:ℕ) := prod_congr rfl (by intro i hi; simp [w,hi])
      _=_ := by simp
  have b : (∏i∈G,w i)=(Fintype.card L-bad.card)^G.card := by
    calc
      _=∏_i∈G,(Fintype.card L-bad.card) := by
        apply prod_congr rfl
        intro i hi
        have no : i∉F := fun hh=>Finset.disjoint_left.mp disj hh hi
        simp [w,no,hi,Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
      _=_ := by simp
  have cc : U.card=Fintype.card C-(F.card+G.card) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ (F∪G)),Finset.card_univ,
      Finset.card_union_of_disjoint disj]
  have c : (∏i∈U,w i)=(Fintype.card L)^U.card := by
    calc
      _=∏_i∈U,Fintype.card L := by
        apply prod_congr rfl
        intro i hi
        have no := (mem_sdiff.mp hi).2
        have nf : i∉F := fun h=>no (mem_union_left G h)
        have ng : i∉G := fun h=>no (mem_union_right F h)
        simp [w,nf,ng]
      _=_ := by simp
  have total := Finset.prod_sdiff (f:=w) (Finset.subset_univ (F∪G))
  change (∏i∈U,w i)*(∏i∈F∪G,w i)=∏i,w i at total
  rw [prod_union disj,a,b,c,one_mul,cc] at total
  unfold assignments
  rw [Fintype.card_piFinset]
  exact total.symm

private theorem bernoulli (x : ℝ) (hx : 0≤x) (hx₁ : x≤1) (k : ℕ) :
    1-(k:ℝ)*x ≤ (1-x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx₁)
    have pos := mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (sq_nonneg x)
    nlinarith only [h,pos]

/-- Losing b labels at k coordinates leaves at least half of the labellings
when the alphabet has size at least 2kb. -/
theorem half_survive (q b k : ℕ) (qb : b≤q) (qpos : 0<q) (limit : 2*k*b≤q) :
    q^k ≤ 2*(q-b)^k := by
  have P : 0<(q:ℝ) := by exact_mod_cast qpos
  have B : (b:ℝ)≤q := by exact_mod_cast qb
  have H : 2*(k:ℝ)*b≤q := by exact_mod_cast limit
  let x : ℝ := (b:ℝ)/q
  have x₀ : 0≤x := by dsimp [x]; positivity
  have x₁ : x≤1 := by dsimp [x]; exact (div_le_one P).mpr B
  have h : (k:ℝ)*x≤1/2 := by
    dsimp [x]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ P).mpr
    linarith
  have p : (1:ℝ)/2 ≤ (1-x)^k := by linarith [bernoulli x x₀ x₁ k]
  have scaled := mul_le_mul_of_nonneg_right p (pow_nonneg P.le k)
  rw [←mul_pow] at scaled
  have id : (1-x)*(q:ℝ)=(q:ℝ)-b := by
    dsimp [x]
    field_simp
  rw [id] at scaled
  have f : (q:ℝ)^k ≤ 2*((q:ℝ)-b)^k := by linarith
  rw [←Nat.cast_sub qb] at f
  exact_mod_cast f

/-- Two specified hit centres and at most J excluded coordinates have enough
surviving labellings to serve as a visible pair in the averaging lemma. -/
theorem pair_visibility {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L]
    [DecidableEq L] (F G : Finset C) (bad : Finset L) (f : C→L)
    (disj : Disjoint F G) (two : F.card=2) (J : ℕ)
    (gcap : G.card≤J) (lab : Fintype.card L=2*bad.card*J) (nonempty : 0<Fintype.card L) :
    Fintype.card (C→L) ≤ (8*bad.card^2*J^2)*(assignments F G bad f).card := by
  classical
  let q := Fintype.card L
  let t := Fintype.card C-(F.card+G.card)
  have subset := Finset.card_le_univ (F∪G)
  rw [Finset.card_union_of_disjoint disj] at subset
  have power : Fintype.card C=t+G.card+2 := by dsimp [t]; omega
  have limit : 2*G.card*bad.card≤q := by
    dsimp [q]
    rw [lab]
    nlinarith [Nat.mul_le_mul_right (2*bad.card) gcap]
  have remain := half_survive q bad.card G.card (Finset.card_le_univ _) nonempty limit
  rw [Fintype.card_fun,assignments_card F G bad f disj]
  change q^(Fintype.card C) ≤ (8*bad.card^2*J^2)*(q^t*(q-bad.card)^G.card)
  rw [power,pow_add,pow_add]
  calc
    _≤(q^t*(2*(q-bad.card)^G.card))*q^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ remain)
    _= _ := by dsimp [q]; rw [lab]; ring

/-- The total number of selected centres across all labellings has exactly
the required normalisation, including the empty-centre case. -/
theorem total_selected {C L : Type*} [Fintype C] [DecidableEq C]
    [Fintype L] [DecidableEq L] [Nonempty L] (bad : Finset L) (J : ℕ)
    (lab : Fintype.card L=2*bad.card*J) :
    (2*J)*(∑σ:C→L,(univ.filter (fun i=>σ i∈bad)).card)=Fintype.card (C→L)*Fintype.card C := by
  classical
  let f : C→L := fun _=>Classical.choice (inferInstance : Nonempty L)
  have fibre (i : C) : ((univ : Finset (C→L)).filter (fun σ=>σ i∈bad)).card=
      (Fintype.card L)^(Fintype.card C-1)*bad.card := by
    have eq : ((univ : Finset (C→L)).filter (fun σ=>σ i∈bad)) =
        assignments ∅ {i} (univ \ bad) f := by
      ext σ
      simp only [assignments,Fintype.mem_piFinset,mem_filter,mem_univ,true_and,
        notMem_empty,ite_false]
      constructor
      · intro h j
        by_cases hi : j=i
        · simpa [hi] using h
        · simp [hi]
      · intro h
        simpa using h i
    rw [eq,assignments_card _ _ _ _ (by simp)]
    have sub := Finset.card_le_univ bad
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad),Finset.card_univ]
    simp only [card_empty,card_singleton,zero_add,pow_one]
    rw [Nat.sub_sub_self sub]
  have pc : (∑σ:C→L,(univ.filter (fun i=>σ i∈bad)).card)=
      Fintype.card C*((Fintype.card L)^(Fintype.card C-1)*bad.card) := by
    calc
      _=∑σ:C→L,∑i:C,if σ i∈bad then (1:ℕ) else 0 :=
        sum_congr rfl (fun σ _=>(Finset.sum_boole _ _).symm)
      _=∑i:C,∑σ:C→L,if σ i∈bad then (1:ℕ) else 0 := sum_comm
      _=∑_i:C,(Fintype.card L)^(Fintype.card C-1)*bad.card := by
        apply sum_congr rfl
        intro i _
        rw [Finset.sum_boole,fibre i]
      _=_ := by simp
  rw [pc,Fintype.card_fun]
  by_cases empty : Fintype.card C=0
  · simp [empty]
  · let q := Fintype.card L
    have id : q^(Fintype.card C-1)*q=q^Fintype.card C := by
      rw [←pow_succ]
      congr 1
      omega
    calc
      _=Fintype.card C*(q^(Fintype.card C-1)*(2*bad.card*J)) := by dsimp [q]; ring
      _=Fintype.card C*(q^(Fintype.card C-1)*q) := by rw [←lab]
      _=_ := by rw [id]; exact Nat.mul_comm _ _

end Erdos132.FiniteVisibility
#print axioms Erdos132.FiniteVisibility.assignments_card
#print axioms Erdos132.FiniteVisibility.half_survive
#print axioms Erdos132.FiniteVisibility.pair_visibility
#print axioms Erdos132.FiniteVisibility.total_selected
