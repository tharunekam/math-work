import Std

namespace Ramsey552.TriangleParity

/-- Least positive representatives of the two signed steps for each index. -/
def step (n : Nat) {h : Nat} (i : Fin h) (positive : Bool) : Int :=
  let a : Int := ↑(n / 3) + 1 + ↑i.val
  if positive then a else ↑n - a

theorem stepBounds {n h : Nat} (room : 6*h+3 ≤ n) (i : Fin h) (b : Bool) :
    (n : Int) < 3*step n i b ∧ 3*step n i b < 2*n := by
  have := i.isLt
  cases b <;> simp [step] <;> omega

theorem stepsInjective {n h : Nat} (room : 6*h+3 ≤ n) (i j : Fin h) (b c : Bool)
    (eq : step n i b = step n j c) : i=j ∧ b=c := by
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;> simp [step] at eq ⊢ <;> first | exact Fin.ext (by omega) | omega

theorem opposite {n h : Nat} (i : Fin h) (b : Bool) :
    step n i (!b) = (n : Int) - step n i b := by
  cases b <;> simp [step] <;> omega

/-- A directed edge in the residue graph, written using an integer congruence. -/
def Adj (n h : Nat) (x y : Fin n) : Prop :=
  ∃ (i : Fin h) (b : Bool), (n : Int) ∣ (y.val : Int) - x.val - step n i b

theorem adjSymm {n h : Nat} {x y : Fin n} (edge : Adj n h x y) : Adj n h y x := by
  obtain ⟨i,b,t,ht⟩ := edge
  refine ⟨i,!b,-t-1,?_⟩
  rw [opposite]
  grind

private theorem noMultiple {n v : Int} (hn : 0 ≤ n) (lo : n < v) (hi : v < 2*n) : ¬ n ∣ v := by
  rintro ⟨t,eq⟩
  by_cases h : t ≤ 1
  · have h' := Int.mul_nonneg hn (show 0 ≤ 1-t by omega)
    grind
  · have h' := Int.mul_nonneg hn (show 0 ≤ t-2 by omega)
    grind

theorem noTriangle {n h : Nat} (room : 6*h+3 ≤ n) (x y z : Fin n)
    (xy : Adj n h x y) (yz : Adj n h y z) (zx : Adj n h z x) : False := by
  obtain ⟨i,b,t,ht⟩ := xy
  obtain ⟨j,c,u,hu⟩ := yz
  obtain ⟨l,e,w,hw⟩ := zx
  have first := stepBounds room i b
  have second := stepBounds room j c
  have third := stepBounds room l e
  have nn : (0 : Int) ≤ n := by omega
  apply noMultiple (v:=step n i b+step n j c+step n l e) nn (by omega) (by omega)
  refine ⟨-(t+u+w),?_⟩
  grind

private def residue {n : Nat} (hn : 0 < (n : Int)) (v : Int) : Fin n :=
  let hnonneg := Int.emod_nonneg v (by omega : (n:Int) ≠ 0)
  ⟨(v%n).toNat, (Int.toNat_lt hnonneg).2 (Int.emod_lt_of_pos v hn)⟩

private theorem residueRep {n : Nat} (hn : 0 < (n : Int)) (v : Int) :
    ((residue hn v).val : Int) = v%n :=
  Int.toNat_of_nonneg (Int.emod_nonneg v (by omega))

private theorem uniqueRep {n u v : Int} (hu : 0 ≤ u ∧ u < n) (hv : 0 ≤ v ∧ v < n)
    (div : n ∣ u-v) : u=v := by
  have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd div)
  rwa [Int.emod_eq_of_lt hu.1 hu.2, Int.emod_eq_of_lt hv.1 hv.2] at eq

/-- A bijective list of neighbor labels. There are two labels for each element of Fin h. -/
theorem exactlyNeighbors {n h : Nat} (room : 6*h+3 ≤ n) (x : Fin n) :
    ∃ f : Fin h × Bool → Fin n,
      (∀ p q, f p=f q → p=q) ∧ (∀ y, Adj n h x y ↔ ∃ p, f p=y) := by
  have hn : 0 < (n:Int) := by omega
  let f := fun (p : Fin h × Bool) => residue hn ((x.val:Int)+step n p.1 p.2)
  have hstep (p : Fin h × Bool) : (n:Int) ∣ ((f p).val:Int)-x.val-step n p.1 p.2 := by
    dsimp only [f]
    rw [residueRep]
    have d := Int.dvd_emod_sub_self (x:=(x.val:Int)+step n p.1 p.2) (m:=(n:Int))
    obtain ⟨w,hw⟩ := d
    exact ⟨w,by omega⟩
  refine ⟨f,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have both := Int.dvd_sub (hstep (j,c)) (hstep (i,b))
    rw [eq] at both
    obtain ⟨w,hw⟩ := both
    have d : (n:Int) ∣ step n i b-step n j c := ⟨w,by dsimp only at hw; omega⟩
    have bi := stepBounds room i b
    have bj := stepBounds room j c
    obtain ⟨e,t⟩ := stepsInjective room i j b c (uniqueRep (by omega) (by omega) d)
    cases e
    cases t
    rfl
  · intro y
    constructor
    · rintro ⟨i,b,div⟩
      refine ⟨(i,b),Fin.ext ?_⟩
      have both := Int.dvd_sub (hstep (i,b)) div
      obtain ⟨w,hw⟩ := both
      have d : (n:Int) ∣ ((f (i,b)).val:Int)-y.val := ⟨w,by dsimp only at hw; omega⟩
      have ey := y.isLt
      have ef := (f (i,b)).isLt
      have := uniqueRep (by omega) (by omega) d
      omega
    · rintro ⟨⟨i,b⟩,rfl⟩
      exact ⟨i,b,hstep (i,b)⟩

#print axioms exactlyNeighbors
#print axioms stepBounds
#print axioms stepsInjective
#print axioms opposite
#print axioms adjSymm
#print axioms noTriangle
end Ramsey552.TriangleParity
